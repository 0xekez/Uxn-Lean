import ZKVM.Proof.Universal.Transform

/-! Divide each twiddle by the distance between the two points in its
fibre once, during planning. Carry the resulting scale in the high
branch. Each butterfly then requires a single multiplication, and the
two output trees are built together. Interpolation between the two
coefficient tables takes place at the leaves of the inverse transform. -/
namespace Uxn.ZK.Proof.Universal.Transform
open Proximity
open Uxn.ZK.Proof.Additive
variable {K : Type} {d : Nat} {f : Binary}

@[specialize] private def both (op : K → K → K → K × K) :
    {d : Nat} → Tree K d → Tree K d → Tree K d → Tree K d × Tree K d
  | _, .one x, .one lo, .one hi =>
    let v := op x lo hi
    (.one v.1,.one v.2)
  | _, .pair x y, .pair a b, .pair c e =>
    let l := both op x a c
    let r := both op y b e
    (.pair l.1 r.1,.pair l.2 r.2)

private theorem both_get (op : K → K → K → K × K) (x a b : Tree K d) (i : VectorBits d) :
    (both op x a b).1.get i = (op (x.get i) (a.get i) (b.get i)).1 ∧
    (both op x a b).2.get i = (op (x.get i) (a.get i) (b.get i)).2 := by
  induction x with
  | one => cases a; cases b; exact ⟨rfl,rfl⟩
  | pair l r il ir =>
    cases a
    cases b
    simp only [both,Table.get]
    cases i 0 <;> simp only [Bool.false_eq_true,if_false,if_true]
    · exact il ..
    · exact ir ..

section
variable [Add K] [Sub K] [Mul K]

@[inline] private def separate (x lo hi : K) : K × K :=
  let b := hi-lo
  (lo-x*b,b)

@[inline] private def combine (x a b : K) : K × K :=
  let left := a+x*b
  (left,left+b)

def normalizedForward : {d : Nat} → Plan K d → Tree K d → Tree K d
  | _, .point, a => a
  | _, .step x _ _ next, .pair lo hi =>
    let v := both separate x lo hi
    .pair (normalizedForward next v.1) (normalizedForward next v.2)

def normalizedInverse (r : K) : {d : Nat} → Plan K d → Tree K d → Tree K d → Tree K d
  | _, .point, .one a, .one b => .one (a+r*(b-a))
  | _, .step x _ _ next, .pair a b, .pair c e =>
    let low := normalizedInverse r next a c
    let high := normalizedInverse r next b e
    let v := both combine x low high
    .pair v.1 v.2

end

variable [Field K]

/- Build the affine twiddle table from its offset and one image per
basis vector. The other entries need only field additions. -/
private def shiftTree (b : K) : {d : Nat} → Tree K d → Tree K d
  | _, .one a => .one (a+b)
  | _, .pair a c => .pair (shiftTree b a) (shiftTree b c)

private theorem shift_get (b : K) (a : Tree K d) (i : VectorBits d) :
    (shiftTree b a).get i = a.get i+b := by
  induction a with
  | one => rfl
  | pair l h il ih =>
    simp only [shiftTree,Table.get]
    cases i 0 <;> simp only [Bool.false_eq_true,if_false,if_true,il,ih]

private def linearTree (a : K) : {d : Nat} → (VectorBits d → K) → Tree K d
  | 0, _ => .one a
  | _+1, g =>
    let l := linearTree a (fun i => g (Cube.push false i))
    .pair l (shiftTree (g (Cube.push true (fun _ => false))) l)

private theorem linearTree_eq (a : K) (g : VectorBits d → K)
    (linear : ∀ x y, g (xorBits x y) = g x + g y) :
    linearTree a g = Table.build (fun i => g i + a) := by
  induction d with
  | zero =>
    have eq := linear Fin.elim0 Fin.elim0
    rw [Subsingleton.elim (xorBits _ _) Fin.elim0] at eq
    have zero := add_left_cancel (show g Fin.elim0 + g Fin.elim0 = g Fin.elim0 + 0 by
      rw [←eq,add_zero])
    rw [linearTree,Table.build,zero,zero_add]
  | succ d ih =>
    have next := ih (fun i => g (Cube.push false i)) (fun x y => by
      rw [← linear,Cube.push_xor]; rfl)
    rw [linearTree,Table.build,next]
    congr 1
    apply ext
    intro i
    rw [shift_get,Table.get_build,Table.get_build,add_right_comm,←linear,Cube.push_xor]
    rw [show xorBits i (fun _ => false) = i by funext j; simp [xorBits]]
    rfl

private def roots (u : Cube f (d+1)) (c : f.K) : Tree f.K d :=
  let inv := u.delta⁻¹
  linearTree (c*inv) (fun i => u.point (Cube.push false i) * inv)

private theorem roots_eq (u : Cube f (d+1)) (c : f.K) :
    roots u c = Table.build (fun i => values u c (Cube.push false i) * u.delta⁻¹) := by
  rw [roots,linearTree_eq]
  · simp only [values,add_mul]
  · intro x y
    rw [←add_mul,←u.add,Cube.push_xor]
    rfl

def normalizedPrepare : {d : Nat} → Cube f d → f.K → Plan f.K d
  | 0, _, _ => .point
  | _+1, u, c =>
    .step (roots u c) 1 1
      (normalizedPrepare u.drop (project u c))

def normalizedMix (u : Cube f d) (x y : f.K) (t : VectorBits 4 → f.K) : Mix f.K d :=
  let inv := (u.vanish (y-x))⁻¹
  ⟨normalizedPrepare u x,normalizedPrepare u y,
    .build fun j => (normalizedPrepare u (t j),u.vanish (t j-x)*inv)⟩

def normalizedFreeze (p : Mix K d) (a b : Tree K d) : Tree (Tree K d) 4 :=
  let u := normalizedForward p.left a
  let v := normalizedForward p.right b
  .build fun j =>
    let t := p.targets.get j
    normalizedInverse t.2 t.1 u v

private def scaled (r : K) (a : Tree K d) := Table.build (fun i => r*a.get i)

open Polynomial in
private theorem transfer_scaled (u : Cube f d) (c t r : f.K) (a : Tree f.K d) :
    transfer u c t (scaled r a) = scaled r (transfer u c t a) := by
  obtain ⟨p,h,rep⟩ := represent u c a
  have eq : Represents u c (scaled r a) (C r * p) := by
    intro i
    rw [scaled,Table.get_build,rep,eval_mul,eval_C]
  have scaledRep := transfer_correct ((natDegree_C_mul_le r p).trans_lt h) eq t
  apply ext
  intro i
  rw [scaledRep,scaled,Table.get_build,transfer_correct h rep t,eval_mul,eval_C]

private theorem normalized_split (u : Cube f (d+1)) (c : f.K) (lo hi : Tree f.K d) :
    normalizedForward (normalizedPrepare u c) (.pair lo hi) =
      .pair (normalizedForward (normalizedPrepare u.drop (project u c))
        (base u c lo (slope u lo hi)))
        (normalizedForward (normalizedPrepare u.drop (project u c))
          (scaled u.delta (slope u lo hi))) := by
  rw [normalizedPrepare,normalizedForward,roots_eq]
  congr 2
  · apply ext
    intro i
    rw [(both_get ..).1,Table.get_build,separate,base,Table.get_build,slope,Table.get_build,
      div_eq_mul_inv]
    ring
  · apply ext
    intro i
    rw [(both_get ..).2,separate,Table.get_build,scaled,Table.get_build,slope,Table.get_build,
      mul_div_cancel₀ _ (delta_ne _)]

private theorem normalized_recenter (u : Cube f d) (x y t r : f.K) (a b : Tree f.K d) :
    normalizedInverse r (normalizedPrepare u t)
      (normalizedForward (normalizedPrepare u x) a)
      (normalizedForward (normalizedPrepare u y) b) =
      blend r (transfer u x t a) (transfer u y t b) := by
  induction d generalizing x y t with
  | zero => cases a; cases b; rfl
  | succ d ih =>
    cases a
    cases b
    rw [normalized_split,normalized_split,normalizedPrepare,roots_eq,normalizedInverse,ih,ih,
      transfer_scaled,transfer_scaled,transfer,transfer]
    conv_rhs => rw [blend,zip]
    congr 1 <;> apply ext <;> intro i
    · rw [(both_get ..).1]
      simp only [Table.get_build,combine,zip_get,expand,blend_at,scaled]
      field_simp [delta_ne u]
      ring
    · rw [(both_get ..).2]
      simp only [Table.get_build,combine,zip_get,expand,blend_at,scaled,other]
      field_simp [delta_ne u]
      ring

theorem normalized_freeze (u : Cube f d) (x y : f.K) (t : VectorBits 4 → f.K)
    (a b : Tree f.K d) :
    normalizedFreeze (normalizedMix u x y t) a b = freeze (mix u x y t) a b := by
  apply ext
  intro j
  simp only [normalizedFreeze,normalizedMix,freeze,mix,Table.get_build,
    normalized_recenter,blend_inverse,recenter]

end Uxn.ZK.Proof.Universal.Transform

import ZKVM.Proof.Universal.Stream

/-! Separate the additive transform into coefficient extraction and
evaluation. Twiddle tables depend only on the domain, so every column
and every recursive subproblem of the same depth reuses them. -/
namespace Uxn.ZK.Proof.Universal.Transform
open Proximity
open Uxn.ZK.Proof.Additive (values transfer project)
abbrev Tree := Uxn.ZK.Proof.Additive.Table

variable {A B R : Type} {d : Nat}

def zip (f : A → B → R) : {d : Nat} → Tree A d → Tree B d → Tree R d
  | _, .one a, .one b => .one (f a b)
  | _, .pair l r, .pair x y => .pair (zip f l x) (zip f r y)

theorem zip_get (f : A → B → R) (a : Tree A d) (b : Tree B d) (i : VectorBits d) :
    (zip f a b).get i = f (a.get i) (b.get i) := by
  induction a with
  | one => cases b; rfl
  | pair l r il ir =>
    cases b
    simp only [zip,Uxn.ZK.Proof.Additive.Table.get]
    cases i 0 <;> simp only [Bool.false_eq_true,if_false,if_true,il,ir]

theorem ext {a b : Tree A d} (all : ∀ i, a.get i = b.get i) : a = b := by
  induction a with
  | one => cases b; exact congrArg _ (all Fin.elim0)
  | pair l r il ir =>
    cases b
    congr 1
    · apply il
      intro i
      simpa only [Uxn.ZK.Proof.Additive.Table.get_pair,Bool.false_eq_true,if_false] using
        all (Cube.push false i)
    · apply ir
      intro i
      simpa only [Uxn.ZK.Proof.Additive.Table.get_pair,if_true] using all (Cube.push true i)

inductive Plan (K : Type) : Nat → Type where
  | point : Plan K 0
  | step {d : Nat} (x : Tree K d) (delta inv : K) (next : Plan K d) : Plan K (d+1)

variable {f : Binary} {K : Type} [Field K]

def prepare : {d : Nat} → Cube f d → f.K → Plan f.K d
  | 0, _, _ => .point
  | _+1, u, c =>
    .step (.build (fun i => values u c (Cube.push false i))) u.delta u.delta⁻¹
      (prepare u.drop (project u c))

def forward : {d : Nat} → Plan K d → Tree K d → Tree K d
  | _, .point, a => a
  | _, .step x _ inv next, .pair lo hi =>
    let b := zip (fun u v => (v-u)*inv) lo hi
    let a := zip (· - ·) lo (zip (· * ·) x b)
    .pair (forward next a) (forward next b)

def inverse : {d : Nat} → Plan K d → Tree K d → Tree K d
  | _, .point, a => a
  | _, .step x delta _ next, .pair lo hi =>
    let a := inverse next lo
    let b := inverse next hi
    let left := zip (· + ·) a (zip (· * ·) x b)
    .pair left (zip (fun v m => v + delta*m) left b)

open Uxn.ZK.Proof.Additive in
theorem split (u : Cube f (d+1)) (c : f.K) (lo hi : Tree f.K d) :
    forward (prepare u c) (.pair lo hi) =
      .pair (forward (prepare u.drop (project u c)) (base u c lo (slope u lo hi)))
        (forward (prepare u.drop (project u c)) (slope u lo hi)) := by
  have eq : zip (fun x y => (y-x)*u.delta⁻¹) lo hi = slope u lo hi := by
    apply ext
    intro i
    rw [zip_get,slope,Table.get_build,div_eq_mul_inv]
  rw [prepare,forward,eq]
  congr 2
  apply ext
  intro i
  rw [zip_get,zip_get,Table.get_build,base,Table.get_build]

open Uxn.ZK.Proof.Additive in
theorem merge (u : Cube f (d+1)) (t : f.K) (lo hi : Tree f.K d) :
    inverse (prepare u t) (.pair lo hi) =
      let a := inverse (prepare u.drop (project u t)) lo
      let b := inverse (prepare u.drop (project u t)) hi
      .pair (expand u t a b false) (expand u t a b true) := by
  rw [prepare,inverse]
  congr 1
  · apply ext
    intro i
    simp only [zip_get,Table.get_build,expand]
  · apply ext
    intro i
    simp only [zip_get,Table.get_build,expand,other,add_mul,add_assoc]

theorem recenter (u : Cube f d) (c t : f.K) (a : Tree f.K d) :
    inverse (prepare u t) (forward (prepare u c) a) = transfer u c t a := by
  induction d generalizing c t with
  | zero => rfl
  | succ d ih =>
    cases a
    rw [split,merge,transfer]
    simp only [ih]

def blend (r : K) (a b : Tree K d) := zip (fun x y => x + r * (y-x)) a b

theorem blend_at (r : K) (a b : Tree K d) (i) :
    (blend r a b).get i = a.get i + r * (b.get i - a.get i) := zip_get _ _ _ _

theorem blend_inverse (p : Plan K d) (r : K) (a b : Tree K d) :
    inverse p (blend r a b) = blend r (inverse p a) (inverse p b) := by
  induction p with
  | point => rfl
  | step x delta inv p ih =>
    cases a with
    | pair a₀ a₁ =>
      cases b with
      | pair b₀ b₁ =>
        change inverse _ (.pair (blend r a₀ b₀) (blend r a₁ b₁)) = _
        rw [inverse,ih,ih,inverse,inverse]
        conv_rhs => rw [blend,zip]
        congr 1 <;> apply ext <;> intro i <;> simp only [blend,zip_get] <;> ring

structure Mix (K : Type) (d : Nat) where
  left : Plan K d
  right : Plan K d
  targets : Tree (Plan K d × K) 4

def mix (u : Cube f d) (x y : f.K) (t : VectorBits 4 → f.K) : Mix f.K d :=
  let inv := (u.vanish (y-x))⁻¹
  ⟨prepare u x,prepare u y,.build fun j => (prepare u (t j),u.vanish (t j-x)*inv)⟩

def freeze (p : Mix K d) (a b : Tree K d) : Tree (Tree K d) 4 :=
  let u := forward p.left a
  let v := forward p.right b
  .build fun j =>
    let t := p.targets.get j
    inverse t.1 (blend t.2 u v)

open Uxn.ZK.Proof.Additive in
theorem freeze_eq (u : Cube f d) (x y : f.K) (t : VectorBits 4 → f.K) (a b : Tree f.K d) :
    freeze (mix u x y t) a b =
      Table.build (fun j => Uxn.ZK.Proof.Additive.extend u x y a b (t j)) := by
  apply ext
  intro j
  simp only [freeze,mix,Table.get_build,blend_inverse,recenter]
  apply ext
  intro i
  rw [blend_at,Uxn.ZK.Proof.Additive.extend,Table.get_build,div_eq_mul_inv]

end Uxn.ZK.Proof.Universal.Transform

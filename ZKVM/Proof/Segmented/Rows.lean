import ZKVM.Proof.Universal.Streaming.Quotient

/-! Build a coset in two parallel passes. Each worker copies a single
inverse to a flat vector and drops the tree immediately. The transpose
then only moves scalar references, never the forest of inverse trees. -/
namespace Uxn.ZK.Proof.Segmented
open Universal Proximity Geometry Transform Uxn.ZK.Proof.Additive
open Streaming (Setup target)

namespace Gates
variable {α : Type} {m : Nat}

private def partition (f : Fin m → α) :
    Nat → (start len : Nat) → start + len ≤ m → Vector α len
  | 0, start, len, _ => Vector.ofFn fun i => f ⟨start + i.val, by omega⟩
  | depth+1, start, len, h =>
    let a := len / 2
    let right := Task.spawn fun _ => partition f depth (start + a) (len - a) (by omega)
    let left := partition f depth start a (by omega)
    (left ++ right.get).cast (by omega)

private theorem partition_eq (f : Fin m → α) (depth start len : Nat) (h : start + len ≤ m) :
    partition f depth start len h = Vector.ofFn fun i => f ⟨start + i.val, by omega⟩ := by
  induction depth generalizing start len with
  | zero => rfl
  | succ d ih =>
    rw [partition]
    apply Vector.ext
    intro i hi
    simp only [Task.spawn, ih, Vector.getElem_cast, Vector.getElem_append, Vector.getElem_ofFn]
    split <;> apply congrArg f <;> apply Fin.ext <;> dsimp
    omega

/-- Avoid worker-local transform buffers on narrow batches. -/
def distribute (depth : Nat) (f : Fin m → α) : Vector α m :=
  if m ≤ 64 then Vector.ofFn f else partition f depth 0 m (by omega)

theorem distribute_eq (depth : Nat) (f : Fin m → α) :
    distribute depth f = Vector.ofFn f := by
  simp only [distribute, partition_eq, Nat.zero_add, ite_self]

end Gates

namespace Rows
open Gates (distribute distribute_eq)
open private Coset.child Coset.children Coset.child_row Coset.address
  from ZKVM.Proof.Universal.Coset

variable {α : Type} {m d : Nat}

/-- The inverse branches on the least significant bit first, so its
children write interleaved indices in the flat vector. -/
private def scatter : {d : Nat} → Nat → Nat → Table α d → Vector α m → Vector α m
  | _, a, _, .one x, y => y.setIfInBounds a x
  | _, a, s, .pair l r, y =>
    scatter (a+s) (s*2) r (scatter a (s*2) l y)

private theorem unchanged (a s : Nat) (x : Table α d) (y : Vector α m) (j : Fin m)
    (outside : ∀ i : Fin (2^d), a+s*i.val ≠ j.val) :
    (scatter a s x y)[j.val] = y[j.val] := by
  induction x generalizing a s y with
  | one =>
    rw [scatter,Vector.getElem_setIfInBounds_ne j.isLt]
    simpa using outside ⟨0,by decide⟩
  | pair _ _ l r =>
    rw [scatter,r,l]
    · intro i
      simpa only [Coset.address,Bool.false_eq_true,if_false] using outside (Coset.child false i)
    · intro i
      simpa only [Coset.address,if_true] using outside (Coset.child true i)

private theorem placed (a s : Nat) (x : Table α d) (y : Vector α m) (j : Fin m)
    (pos : 0 < s) (i : Fin (2^d)) (eq : a+s*i.val = j.val) :
    (scatter a s x y)[j.val] = x.get (Coset.addr d i) := by
  induction x generalizing a s y with
  | one =>
    have bound : i.val < 1 := i.isLt
    have same : a = j.val := by rw [show i.val = 0 by omega] at eq; simpa using eq
    rw [scatter,Vector.getElem_setIfInBounds j.isLt,if_pos same]
    rfl
  | pair _ _ l r =>
    obtain ⟨b,i,rfl⟩ := Coset.children i
    rw [Coset.address] at eq
    rw [scatter,Coset.child_row,Table.get_pair]
    cases b
    · simp only [Bool.false_eq_true,if_false] at eq ⊢
      rw [unchanged]
      · exact l _ _ _ (by omega) i eq
      intro q hq
      have same : a+s*(2*q.val+1) = a+s*(2*i.val) := by
        simp only [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc]
        omega
      have := Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel same)
      omega
    · simp only [if_true] at eq ⊢
      exact r _ _ _ (by omega) i eq

private def vector [Zero α] (x : Table α d) : Vector α (2^d) :=
  scatter 0 1 x (Vector.replicate _ 0)

private theorem vector_get [Zero α] (x : Table α d) (i : Fin (2^d)) :
    (vector x)[i.val] = x.get (Coset.addr d i) :=
  placed 0 1 _ _ _ (by decide) i (by simp)

@[noinline] private def transpose [Zero α] (f : Fin m → Table α d) :
    Vector (Vector α m) (2^d) :=
  let columns := distribute 4 fun j => vector (f j)
  distribute 4 fun i => Vector.ofFn fun j => columns[j.val][i.val]

private theorem transpose_eq [Zero α] (f : Fin m → Table α d) :
    transpose f = Coset.rows (d := d) f := by
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  simp only [transpose,distribute_eq,Vector.getElem_ofFn]
  exact (vector_get (f ⟨j,hj⟩) ⟨i,hi⟩).trans (Coset.rows_get f ⟨i,hi⟩ ⟨j,hj⟩).symm

variable {c h k : Nat} (p : Setup c h) (x : Fin k → Streaming.Pair c h)

def cache (t : Scalar c h) : Coset.Sample c h k :=
  let u := Constraint.subspace c 0 (h+1)
  let q := p.targets.get (target t)
  ⟨transpose (d := h) fun j =>
      let col := x j
      wordInverse q.2 q.1 col.1 col.2,
    Vector.ofFn (fun i => values u t (Adjacent.row h i)),
    (u.vanish (t-Constraint.outside c 0 (h+1)))⁻¹⟩

theorem cache_eq (t : Scalar c h) :
    cache p x t =
      cosetCache (fun j _ => (Streaming.slice p (Vector.ofFn x) (target t))[j.val]) t := by
  simp only [cache,transpose_eq,cosetCache,Streaming.slice,Stripe.generate_eq,Vector.getElem_ofFn]
  rfl

end Rows
end Uxn.ZK.Proof.Segmented

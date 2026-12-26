import ZKVM.Proof.Additive.Quotient

/-!
Slice the public evaluation domain into sixteen translates of the
row subspace. Two distinct nonzero translates serve as the second
and third interpolation cosets for the quotient calculation.
-/
namespace Uxn.ZK.Proof.Additive
open Constraint Proximity Columns

variable {n b h : Nat}

abbrev Label := VectorBits 4

def embed (b h : Nat) (j : Label) : Position b h :=
  fun t => if t.val < dim b h then false else j ⟨t.val-dim b h,by unfold dim; omega⟩

def select (i : Position b h) : Label :=
  fun j => if le : dim b h+j.val < h+(b+3) then i ⟨_,le⟩ else false

def localIndex (i : Position b h) : Constraint.Address b h :=
  fun j => i (j.castLE (fits b h))

theorem reassemble (i : Position b h) :
    xorBits (Cube.extend _ (localIndex i)) (embed b h (select i)) = i := by
  funext t
  by_cases le : t.val < dim b h
  · simp [xorBits,Cube.extend,embed,localIndex,le]
  · have eq : dim b h + (t.val-dim b h) = t.val := Nat.add_sub_of_le (le_of_not_gt le)
    simp [xorBits,Cube.extend,embed,select,le,eq,t.isLt]

def label (n b h : Nat) (j : Label) := (domain n b h).point (embed b h j)

theorem value_eq (n : Nat) (i : Position b h) :
    values (subspace n b h) (label n b h (select i)) (localIndex i) = (domain n b h).point i := by
  exact ((domain n b h).add _ _).symm.trans (congrArg _ (reassemble i))

def unit (a : Fin 4) : Label := fun j => j == a

def second (n b h : Nat) : Base n b h := label n b h (unit 0)
def third (n b h : Nat) : Base n b h := label n b h (unit 1)

theorem coset_bit (b h : Nat) (i : Constraint.Address b h) (a : Label) (j : Fin 4)
    (le : dim b h+j.val < h+(b+3)) :
    xorBits (Cube.extend (h+(b+3)) i) (embed b h a) ⟨_,le⟩ = a j := by
  have no : ¬ dim b h+j.val < dim b h := by omega
  simp [xorBits,Cube.extend,embed,no]

theorem distinct {a c : Label} (n b h : Nat) (j : Fin 4) (le : dim b h + j.val < h+(b+3))
    (ne : a j ≠ c j) : Apart (subspace n b h) (label n b h a) (label n b h c) := by
  apply apart_of_ne
  intro i k eq
  let u := domain n b h
  change u.point (Cube.extend _ i) + u.point (embed b h a) =
    u.point (Cube.extend _ k) + u.point (embed b h c) at eq
  rw [← u.add,← u.add] at eq
  have hit := congrFun (u.inj eq) ⟨_,le⟩
  rw [coset_bit b h i a j le,coset_bit b h k c j le] at hit
  exact ne hit

theorem no_label (n b h : Nat) : label n b h (fun _ => false) = 0 := by
  have eq : embed b h (fun _ => false) = fun _ => false := by funext; simp [embed]
  rw [label,eq,Cube.point_zero]

theorem sepB (n b h : Nat) : Apart (subspace n b h) 0 (second n b h) := by
  rw [← no_label n b h]
  exact distinct n b h 0 (by simp [dim]; omega) (by decide)

theorem sepC (n b h : Nat) : Apart (subspace n b h) 0 (third n b h) := by
  rw [← no_label n b h]
  exact distinct n b h 1 (by simp [dim]; omega) (by decide)

theorem sepBC (n b h : Nat) : Apart (subspace n b h) (second n b h) (third n b h) :=
  distinct n b h 0 (by simp [dim]; omega) (by decide)

theorem hidden (n b h : Nat) (j : Label) :
    Apart (subspace n b h) (outside n b h) (label n b h j) :=
  (domain n b h).away (outside_domain n b h) (fits b h) (embed b h j)

theorem sepA (n b h : Nat) : Apart (subspace n b h) (outside n b h) 0 := by
  rw [← no_label n b h]
  exact hidden n b h _

end Uxn.ZK.Proof.Additive

import ZKVM.Proof.RO.Coordinates
import ZKVM.Proof.RO.Frames

/-!
In one coordinate an unseen answer scores one. Two revealed answers
score two if equal and zero otherwise. This is fair in either order,
even when one side has already been read before the trial starts.
-/
namespace Uxn.ZK.Proof.RO.Block

def equalBit : Option Bool → Option Bool → Nat
  | some a, some b => if a = b then 2 else 0
  | _, _ => 1

private theorem first (b : Option Bool) :
    equalBit (some false) b + equalBit (some true) b = 2 * equalBit none b := by
  rcases b with _ | (_|_) <;> rfl

private theorem second (a : Option Bool) :
    equalBit a (some false) + equalBit a (some true) = 2 * equalBit a none := by
  rcases a with _ | (_|_) <;> rfl

private def cell (x y : Bits) (t : History) :=
  if x = y then 1 else equalBit (t.lookup x) (t.lookup y)

private theorem fair (x y : Bits) : Fair (cell x y) := by
  intro t k missing
  by_cases same : x = y
  · simp [cell,same]
  simp only [cell,if_neg same]
  by_cases a : x = k
  · subst k
    simp only [List.lookup,beq_self_eq_true,beq_eq_false_iff_ne.mpr (Ne.symm same),
      missing]
    exact first _
  by_cases b : y = k
  · subst k
    simp only [List.lookup,beq_self_eq_true,beq_eq_false_iff_ne.mpr same,
      missing]
    exact second _
  simp [List.lookup,beq_eq_false_iff_ne.mpr a,beq_eq_false_iff_ne.mpr b,Nat.two_mul]

def compare (s u : Bits) : Coordinates where
  point i := cell (key s i) (key u i)
  fair _ := fair _ _
  separate k := by
    obtain ⟨j,out⟩ := coordinate k
    exact ⟨j,fun i ne t b => by simp [cell,List.lookup,beq_eq_false_iff_ne.mpr (out i ne s),
      beq_eq_false_iff_ne.mpr (out i ne u)]⟩

theorem price {s : Bits} {t : History} (fresh : s ∉ frames t) (u : Bits) (n : Nat) :
    (compare s u).value n t = 1 := by
  refine ((compare s u).fixed n t 1 ?_).trans (one_pow _)
  intro i _
  simp [compare,cell,untouched fresh,equalBit]

def Same (t : History) (n : Nat) (s u : Bits) : Prop :=
  s ≠ u ∧ ∀ i < n, ∃ b, t.lookup (key s i) = some b ∧ t.lookup (key u i) = some b

theorem Same.symm {t : History} {n : Nat} {s u : Bits} (h : Same t n s u) :
    Same t n u s := by
  refine ⟨h.1.symm,?_⟩
  intro i hi
  obtain ⟨b,x,y⟩ := h.2 i hi
  exact ⟨b,y,x⟩

theorem Same.score {t : History} {n : Nat} {s u : Bits} (h : Same t n s u) :
    (compare s u).value n t = 2^n := by
  apply Coordinates.fixed
  intro i hi
  obtain ⟨b,x,y⟩ := h.2 i hi
  have different : key s i ≠ key u i := fun eq => h.1 (key_injective eq).2
  simp [compare,cell,different,x,y,equalBit]

end Uxn.ZK.Proof.RO.Block

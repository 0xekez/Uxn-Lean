import ZKVM.Proof.Universal.Batch

/-! A permutation check compares two products at the same challenge.
For fixed lists, the number of misleading challenges is bounded by the
larger list length, including repeated entries. -/
namespace Uxn.ZK.Proof.Universal.Batch

structure Check (K : Type) where
  permutation ::
  left : List K
  right : List K

namespace Check
variable {K : Type}

def size (test : Check K) := max test.left.length test.right.length

variable [Field K]

def SoundAt (z : K) (test : Check K) :=
  product z test.left = product z test.right → test.left.Perm test.right

theorem exceptions (test : Check K) :
    ∃ bad : Finset K, bad.card ≤ test.size ∧ ∀ z ∉ bad, test.SoundAt z := by
  by_cases h : test.left.Perm test.right
  · exact ⟨∅, by simp, fun _ _ _ => h⟩
  obtain ⟨bad, bound, hit⟩ := product_law K _ _ h
  exact ⟨bad, bound, fun z clean eq => False.elim (clean (hit z eq))⟩

end Check
end Uxn.ZK.Proof.Universal.Batch

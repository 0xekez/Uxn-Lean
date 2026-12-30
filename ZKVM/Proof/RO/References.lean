import ZKVM.Proof.RO.Cut
import ZKVM.Proof.RO.PartialDigest

/-! Bound the number of digest references in a frame, including both children of a Merkle node. -/
namespace Uxn.ZK.Proof.RO

structure References (L : Nat) where
  names : Bits → List Coins
  size : ∀ s, (names s).length ≤ L

namespace References
variable {L : Nat} (a : References L)

private def pair (s u : Bits) := (a.names u).map (s,·)

private theorem flat_bound {α β : Type} (xs : List α) (f : α → List β)
    (size : ∀ x, (f x).length ≤ L) : (xs.flatMap f).length ≤ xs.length * L := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (size x)

end References
end Uxn.ZK.Proof.RO

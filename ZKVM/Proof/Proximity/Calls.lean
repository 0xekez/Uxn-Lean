import ZKVM.Proof.Proximity.Pick
import ZKVM.Proof.Proximity.System
import ZKVM.Proof.Proximity.Decode

namespace Uxn.ZK.Proof.Proximity

private theorem sum_limit {α : Type} {m : Nat} (xs : List α) (cost : α → Nat)
    (each : ∀ x ∈ xs, cost x ≤ m) : (xs.map cost).sum ≤ xs.length * m := by
  have bound := (xs.map cost).sum_le_card_nsmul m (by
    intro k mem
    obtain ⟨x,hit,rfl⟩ := List.mem_map.mp mem
    exact each x hit)
  simpa using bound

private theorem lengths {α β : Type} {m k : Nat} (xs : List α) (f : α → List β)
    (size : xs.length = k) (each : ∀ x, (f x).length ≤ m) : (xs.flatMap f).length ≤ k*m := by
  rw [List.length_flatMap,← size]
  exact sum_limit _ _ (fun x _ => each x)

end Uxn.ZK.Proof.Proximity

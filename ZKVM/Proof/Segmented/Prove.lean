import ZKVM.Proof.Universal.Scale.Entropy
import ZKVM.Proof.Universal.Codec.Decode
import ZKVM.Proof.Universal.Scale.VerifyIndexed
import ZKVM.Proof.Segmented.Finish
import ZKVM.Proof.Segmented.Mix
import ZKVM.Proof.Segmented.Gates

/-! Retain commitment columns and release the base mask tape after use. -/
namespace Uxn.ZK.Proof.Segmented.Prove
open Universal Geometry Circuit Streaming

variable {n c h k l s : Nat} (p : Setup c h) (r : Circuit.Randomness c h k l s)

@[noinline] private def store (t : PrivateRows c h k) (m : Fin k → Cells c h) : Columns c h k :=
  if (FieldAt c h).width ≤ 64 then Columns.build p t m else Columns.flat p t m

private theorem store_eq (t : PrivateRows c h k) (m : Fin k → Cells c h) :
    (store p t m).unpack = coefficients p t m := by
  unfold store
  split <;> simp

/-- The base tape can be released once its commitment columns are stored.
None of the remaining rounds reads that component. -/
private def remaining : Circuit.Randomness c h k l s :=
  { r with base := fun _ => PointPlan.zero (Constraint.dim 0 (h+1)) }

end Uxn.ZK.Proof.Segmented.Prove

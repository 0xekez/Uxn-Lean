import ZKVM.Proof.Universal.Streaming.Opening
import ZKVM.Proof.Universal.Wide.Compress

/-! Compute the table for the auxiliary commitment on all shifted points. -/
namespace Uxn.ZK.Proof.Universal.Streaming
open RO Protocol Proximity Geometry Circuit Transform Uxn.ZK.Proof.Additive
variable {c h l : Nat}

/-- Auxiliary columns are narrow, and are opened at all shifted points.
Keep the full table for this commitment only. -/
def auxiliary (p : Setup c h) (y : Coefficients c h l) : Storage c h l :=
  Stripe.generate fun i =>
    let a := y[i.val]
    Table.build fun b =>
      let t := p.targets.get b
      wordInverse t.2 t.1 a.1 a.2

theorem auxiliary_eq (p : Setup c h) (y : Coefficients c h l) :
    auxiliary p y = dense p y := by
  simp only [auxiliary,dense,Stripe.generate_eq,wordInverse_eq]
  rfl

end Uxn.ZK.Proof.Universal.Streaming

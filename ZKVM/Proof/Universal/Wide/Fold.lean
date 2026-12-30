import ZKVM.Proof.Universal.WordFold
import ZKVM.Proof.Universal.Wide.Evaluation

/-! Keep the group challenge and the running Horner product in native
lanes. Only the input residuals and final group result cross the field
representation boundary. The same evaluator handles dense and streamed
quotient tables. -/
namespace Uxn.ZK.Proof.Universal.Geometry
open Proximity.Binary Wide
open Uxn.ZK.Proof.Additive (second third)
open private fillRows fillRows_eq from ZKVM.Proof.Universal.WordFold
open private score from ZKVM.Proof.Universal.Coset

set_option maxRecDepth 4096
set_option exponentiation.threshold 512
set_option maxHeartbeats 800000

variable {c h k s : Nat} {slots : Fin s → Row h}
variable (g : Air (grid c slots) (Fin k)) (z : Scalar c h)

@[noinline] private def wideEvaluate (plan : Evaluation z) (a : Fin s) (p : Scalar c h)
    (x y : Vector (Scalar c h) k) :=
  plan.run (g.run a p (fun j => x[j.val]) (fun j => y[j.val]))

private def wideGroup (w : Coset.Sample c h k) (a : Fin s) : Cells c h :=
  let plan := Evaluation.prepare z
  let mask := Adjacent.index (slots a)
  fillRows h fun i =>
    let j := Coset.shift mask i
    wideEvaluate g z plan a w.points[i.val] w.rows[i.val] w.rows[j.val] * w.den

@[csimp] theorem evalGroup_wide : @evalGroup = @wideGroup := by
  funext c h k s slots g z w a
  simp only [evalGroup,wideGroup,fillRows_eq,score,wideEvaluate,Evaluation.correct]
  rfl

end Uxn.ZK.Proof.Universal.Geometry

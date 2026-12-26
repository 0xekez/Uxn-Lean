import ZKVM.Proof.Universal.General
import ZKVM.Proof.Universal.Producer.Issue
import ZKVM.Proof.Universal.Producer.Witness
import ZKVM.Proof.Universal.PublicData.Shape
import ZKVM.Proof.Universal.GateMachine.Residuals

/-! The three machines share the instruction layout. Both the number of
columns and the number of gates are affine in the public clock width. -/
namespace Uxn.ZK.Proof.Universal
open Uxn.ZK.Proof.Stream

theorem uxn_counts : uxn.Counts := by
  intro I e n x y head _
  change Counter e (fun i => Controller.Grid.width (x i)) ∧
    Counter e (fun i => 5842 + 38 * (x i).logSteps)
  simp only [Controller.Grid.size]
  exact ⟨(Counter.const _ 2159).add ((Counter.const _ 6).mul head.log),
    (Counter.const _ 5842).add ((Counter.const _ 38).mul head.log)⟩

theorem uxn_routed : uxn.Routed := by
  intro I u n c x y h j t site log
  exact ⟨GateMachine.pagePair (x := x) (y := y) site log,
    GateMachine.hostPair (x := x) (y := y) site log⟩

theorem uxn_programs (gates : uxn.Local) (trace : uxn.SourceStream) :
    Programs execution uxn.argument :=
  uxn.machines (Processor.shape uxn_counts) (gates.layout uxn_routed)
    (gates.streams uxn_routed) (uxn.witnessMachine trace uxn_routed)

end Uxn.ZK.Proof.Universal

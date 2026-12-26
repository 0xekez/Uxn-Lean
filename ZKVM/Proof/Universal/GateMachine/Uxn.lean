import ZKVM.Proof.Universal.General
import ZKVM.Proof.Universal.GateMachine.Residuals
import ZKVM.Proof.Universal.GateMachine.Host.Check
import ZKVM.Proof.Universal.ProcessorGates

/-! The general processor's local constraints and ports are computable
from the opened columns, the site and the public statement. -/
namespace Uxn.ZK.Proof.Universal
open GateMachine

theorem uxn_local : uxn.Local := by
  intro I u n x y c h v j t p ctx _
  have core := (processor p).rewire (fun i => Controller.Grid.first (x i))
    (fun _ data => Vec.left data p.ready.width (.const _ Cpu.PageUnit.width))
  have host := controller p ctx (Host.checks p ctx)
  exact ⟨core.append host.air,Controller.Grid.ports (x := x) (y := y) p.ready.width ctx.log⟩

end Uxn.ZK.Proof.Universal

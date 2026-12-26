import ZKVM.Proof.Universal.GateMachine.Memory
import ZKVM.Proof.Universal.Relay.Checked
import ZKVM.Proof.Universal.Relay.Produce
import ZKVM.Proof.Universal.GateMachine.Physical
import ZKVM.Proof.Universal.GateMachine.Lift

/-! The six sets of residuals are evaluated in their exact order.
No extra oracle accesses are needed for any peripheral check. -/
namespace Uxn.ZK.Proof.Universal
open Compute Arithmetic Geometry GateMachine AdjacentAir
open Uxn.ZK.Proof.Domain (Known)
open AdjacentAir.Peripherals (coreWire memWire argWire memAux argAux writeAux)

theorem Processor.Local.residuals {p : Processor} (ok : p.Local) (route : p.Routed) : p.Residuals := by
  intro I u n x y c h j a t site ctx base table
  let k := fun i => p.columns (n i) (x i) (y i)
  have cols : Count u k := coreCount (k := k) site.height base
  obtain ⟨cpu,ports⟩ := ok (n := n) (x := x) (y := y) site ctx.toStatement cols
  have w := site.ready.width
  have main := cpu.rewire (fun i => Fin.castAdd 8 ∘ coreWire (h i) (k i))
    (fun _ data => coreData w site.height cols data)
  have copy := (bridge site ctx cols ports).air.rewire (fun _ => Fin.castAdd 8)
    (fun _ data => Vec.left data w base)
  let wire := fun i => Peripherals.extend (memWire (h i) (k i)) memAux
  have mem := (memory site ctx.alpha).air.rewire wire
    (fun _ data => memoryData w site.height cols data)
  have init := (GateMachine.boot (x := x) site ctx.log table).air.rewire wire
    (fun _ data => memoryData w site.height cols data)
  have arg := (args site ctx).air.rewire
    (fun i => Peripherals.extend (argWire (h i) (k i)) argAux)
    (fun _ data => argData w site.height cols data)
  have out := (writes site ctx cols ports).air.rewire
    (fun i => Peripherals.extend (coreWire (h i) (k i)) writeAux)
    (fun _ data => writeData w site.height cols data)
  obtain ⟨page,host⟩ := route (n := n) (x := x) (y := y) site ctx.log
  exact checkedBundle (p := fun i => p.routing (n i) (c i) (x i) (y i)) (y := y)
    site cols ctx.alpha page host (main.append (copy.append (mem.append (init.append (arg.append out)))))

theorem Processor.Local.layout {p : Processor} (ok : p.Local) (route : p.Routed) : p.family.Layout :=
  Processor.Residuals.layout (Processor.Local.residuals ok route)

theorem Processor.Local.streams {p : Processor} (ok : p.Local) (route : p.Routed) : p.family.GateStreams :=
  Processor.Residuals.streams (Processor.Local.residuals ok route)

end Uxn.ZK.Proof.Universal

import ZKVM.Proof.Universal.GateMachine.ControllerPorts
import ZKVM.Proof.Universal.GateMachine.Layout

/-! Evaluate the host clock, reset and final state pins, and the
cross-row link at a verifier opening or a prover evaluation point. -/
namespace Uxn.ZK.Proof.Universal.GateMachine
open Compute Arithmetic Geometry
open Uxn.ZK.Proof.Domain (Known)

variable {I : Type} {u : Env I} {c h n : I → Nat} {x : I → PublicInput} {y : I → PublicOutput}
    {j : (i : I) → Fin (h i+1)} {t : (i : I) → Scalar (c i) (h i)}

theorem controller (p : Site u c h j t) (ctx : Statement u n x y)
    (checks : ∀ r : Rows c h (fun i => Controller.Grid.width (x i)), Read u c h r →
      Known u (Producer.F c h) (fun i =>
        (Controller.Grid.checks (c i) (h i) (x i) (y i)).run (t i) (r i))) :
    Evaluated p (fun i => Controller.Grid.layout (c i) (h i) (x i) (y i)) where
  body r data := by
    have enable := ControllerPorts.enabled (x := x) p.ready.width data
    have final := p.ready.mul (p.suffix (x := x) ctx.log) (p.mark 15)
    exact (Known.singleton (enable.sub final)).append (checks r data)
  entry _ data := Vec.minus (ControllerPorts.input (x := x) p.ready.width ctx.log data)
    (ControllerPorts.initial (x := x) p.ready ctx.log) p.ready.width
  exit _ data := Vec.singleton
    ((ControllerPorts.stopped (x := x) p.ready.width ctx.log data).sub p.ready.one)
  input _ data := ControllerPorts.input (x := x) p.ready.width ctx.log data
  output _ data := ControllerPorts.output (x := x) p.ready.width ctx.log data

end Uxn.ZK.Proof.Universal.GateMachine

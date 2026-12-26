import ZKVM.Proof.Universal.GateMachine.Host.Current
import ZKVM.Proof.Universal.GateMachine.Host.Scan

/-! Inputs shared by the tests and destinations of all 17 arms. -/
namespace Uxn.ZK.Proof.Universal.GateMachine.Host
open Compute Arithmetic Proximity Controller
variable {I : Type}

structure Facts (u : Env I) (f : I → Binary) {d : I → Nat}
    (p : (i : I) → Context (f i).K (d i)) : Prop where
  enabled : Value u f (fun i => (p i).enabled)
  now : Current u f (fun i => (p i).now)
  cpu : CpuData u f (fun i => (p i).cpu)
  device : SignalsData u f (fun i => (p i).device)
  payload : Vec u f (fun i => (p i).payload)
  final : Value u f (fun i => (p i).final)
  index : Vec u f (fun i => (p i).delta.index)
  offset : Vec u f (fun i => (p i).delta.offset)
  vectorZero : Value u f (fun i => (p i).delta.vectorZero)
  newVectorZero : Value u f (fun i => (p i).delta.newVectorZero)
  statusZero : Value u f (fun i => (p i).delta.statusZero)
  payloadZero : Value u f (fun i => (p i).delta.payloadZero)

end Uxn.ZK.Proof.Universal.GateMachine.Host

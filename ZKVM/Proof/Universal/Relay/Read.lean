import ZKVM.Proof.Universal.Relay.Host
import ZKVM.Proof.Universal.Relay.Peripheral
import ZKVM.Proof.Universal.GateMachine.Core

namespace Uxn.ZK.Proof.Universal.GateMachine
open Compute
variable {I : Type}

def ReadPair (u : Env I) {c h k l : I → Nat}
    (v : (i : I) → Relay.Pair (c i) (h i) (k i) (l i)) : Prop :=
  (∀ r : Rows c h k, Read u c h r → Read u c h (fun i => (v i).input.run (r i))) ∧
  (∀ r : Rows c h k, Read u c h r → Read u c h (fun i => (v i).output.run (r i)))

end Uxn.ZK.Proof.Universal.GateMachine

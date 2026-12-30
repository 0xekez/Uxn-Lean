import ZKVM.Proof.Universal.Wire

/-! The two private assignments and their algebraic correctness. -/
namespace Uxn.ZK.Proof.Universal.Circuit
open Geometry

abbrev PrivateRows (c h k : Nat) := Mat (Fin k) (Row h) (Scalar c h)

structure Witness (c h k l : Nat) where
  before : PrivateRows c h k
  after : Scalar c h → PrivateRows c h l

variable {n c h k l s : Nat} (v : Circuit n c h k l s) (t : Witness c h k l)

def Honest := ∀ a, (v.gates a).Valid (Fin.append t.before (t.after a))

end Uxn.ZK.Proof.Universal.Circuit

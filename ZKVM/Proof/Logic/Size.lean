import ZKVM.ZK

/-! The base of the polynomial overhead in System.ofMachines. -/
namespace Uxn.ZK.Proof.Logic.Processor

def size (n : Nat) (x : PublicInput) := n+x.logSteps+2

end Uxn.ZK.Proof.Logic.Processor

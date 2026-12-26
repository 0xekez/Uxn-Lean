import ZKVM.Proof.Compiler.Result
import ZKVM.Proof.Size.Polynomial

/-! Charge the prover for the step budget and the verifier for the supplied proof bytes. -/
namespace Uxn.ZK.Proof.Compiler
open Code Logic.Processor

def proverTime (d n : Nat) (x : PublicInput) (w : Stdin) :=
  ((bits (x,w)).length+x.steps+1) * size n x ^ d

def verifierTime (d n : Nat) (x : PublicInput) (z : Receipt) :=
  ((bits (x,z.output)).length+1) * (size n x+z.proofBytes.size)^d

end Uxn.ZK.Proof.Compiler

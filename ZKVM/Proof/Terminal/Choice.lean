import ZKVM.Proof.Terminal.Index

/-! Extract the bit appended to the end of a vector. -/
namespace Uxn.ZK.Proof.Ending
open Proximity Compute
theorem push_bits (d j : Nat) (z : Bool) :
    Cube.push z (Routing.bits d j) = Routing.bits (d+1) (2*j+z.toNat) := by
  funext i
  cases i using Fin.cases with
  | zero => cases z <;> simp [Cube.push,Routing.bits,Nat.testBit_zero]
  | succ k =>
    simp only [Cube.push,Fin.cons_succ,Routing.bits,Fin.val_succ,Nat.testBit_succ]
    rw [show (2*j+z.toNat)/2 = j by cases z <;> simp; omega]

end Uxn.ZK.Proof.Ending

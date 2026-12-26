import ZKVM.Proof.Serial.Chunk
import ZKVM.Proof.Size.Polynomial

/-! A Rice-coded path field adds one byte, one delimiter bit and
a quotient bounded by the original field size. -/
namespace Uxn.ZK.Proof.Size

theorem Poly.chunkCost {n : Quantity} (h : Poly n) :
    Poly (fun k x y => Serial.chunkCost (n k x y)) :=
  (h.add (h.mono (fun _ _ _ => Nat.div_le_self _ 256))).add (.const 9)

end Uxn.ZK.Proof.Size

import ZKVM.Proof.Serial.Chunk
import ZKVM.Proof.Terminal.Index

/-! The bit machine for emitting a path field uses a right shift and
the eight remainder bits from the same length counter. -/
namespace Uxn.ZK.Proof.Compute

theorem Count.chunkCost {I : Type} {u : Env I} {n : I → Nat} (h : Count u n) :
    Count u (fun i => Serial.chunkCost (n i)) :=
  (h.add (h.shr (.const _ 8))).add (.const _ 9)

theorem Poly.chunkCost {I : Type} {s n : I → Nat} (h : Poly s n) :
    Poly s (fun i => Serial.chunkCost (n i)) :=
  (h.add (h.mono (fun _ => Nat.div_le_self _ 256))).add (.const 9)

theorem Computes.chunk {I : Type} {u : Env I} {x : I → Bits} (h : Computes u x) :
    Computes u (fun i => Serial.Form.chunk.put (x i)) := by
  have high : Count u (fun i => (x i).length / 256) := h.length.shr (.const _ 8)
  have low : Count u (fun i => (x i).length % 256) :=
    (h.length.sub ((Count.const _ 256).mul high)).congr (fun _ => by simp only [Nat.mod_eq_sub_mul_div])
  exact (high.code.append ((Count.const _ 8).bits low)).append h

end Uxn.ZK.Proof.Compute

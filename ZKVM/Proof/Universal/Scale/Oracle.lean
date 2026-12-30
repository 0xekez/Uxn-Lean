import ZKVM.Proof.Universal.Streaming.Opening
import ZKVM.Proof.Universal.Codec.Types

/-! Byte storage for digests with one byte per bit. -/
namespace Uxn.ZK.Proof.Universal.Scale

def shrink (bs : Bits) : ByteArray :=
  ⟨bs.toArray.map fun b => if b then 1 else 0⟩

def expand (v : ByteArray) : Bits := v.data.toList.map (· == 1)

@[simp] theorem expand_shrink (bs : Bits) : expand (shrink bs) = bs := by
  have eq : (fun b : Bool => ((if b then 1 else 0 : UInt8) == 1)) = id := by
    funext b; cases b <;> rfl
  simp only [expand,shrink,Array.toList_map,List.map_map,Function.comp_def,eq,
    List.map_id]

end Uxn.ZK.Proof.Universal.Scale

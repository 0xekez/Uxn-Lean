import ZKVM.Proof.Universal.Codec.Types
import ZKVM.Proof.Universal.EmitBytes

/-! Stream a single materialized path through the byte writer on each
iteration. No list of expanded packets survives the iteration. -/
namespace Uxn.ZK.Proof.Universal

namespace EmitBytes
open private Writer Writer.mk packet commit many unary finish from ZKVM.Proof.Universal.EmitBytes

def bundle (label : Bits) (b : Codec.Bundle) : ByteArray :=
  let start := Writer.mk ByteArray.empty []
  let w := many (commit label) start b.commits
  finish (b.packets.foldl (fun out p => packet out p.expand) (unary w b.packets.length))

theorem bundle_eq (label : Bits) (b : Codec.Bundle) : bundle label b = encode label b.expand := by
  simp only [bundle,encode,Codec.Bundle.expand,many,List.length_map,List.foldl_map]

end EmitBytes

namespace Codec

def encode (label : Bits) (b : Bundle) : ByteArray := EmitBytes.bundle label b

theorem encode_eq (label : Bits) (b : Bundle) : encode label b = Serial.encode label b.expand := by
  rw [encode,EmitBytes.bundle_eq,EmitBytes.encode_fast]

end Codec
end Uxn.ZK.Proof.Universal

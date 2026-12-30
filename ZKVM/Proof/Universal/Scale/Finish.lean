import ZKVM.Proof.Universal.Scale.Oracle
import ZKVM.Proof.Universal.Streaming.Later
import ZKVM.Proof.Universal.Scale.Gather

/-! Select the requested paths after the final challenge. The codec
forces each path independently and never retains a list of open rows. -/
namespace Uxn.ZK.Proof.Universal.Scale
open Protocol

private def packet {ls : List Layer} (p : Pick ls) : Codec.Pkt :=
  let l := ls[p.position]
  ⟨⟨p.position.val,l.height,l.id,p.index⟩,fun _ => l.tree.path p.index⟩

def close (ls : List Layer) (ps : List (Pick ls)) : Codec.Bundle :=
  ⟨ls.map Layer.commit,ps.map packet⟩

theorem close_eq (ls : List Layer) (ps : List (Pick ls)) :
    (close ls ps).expand = Protocol.finish ls ps := by
  simp only [close,Codec.Bundle.expand,Protocol.finish,List.map_map]
  rfl

end Uxn.ZK.Proof.Universal.Scale

import ZKVM.Proof.Serial.Bytes

/-! A transcript whose authentication paths can be materialized independently. -/
namespace Uxn.ZK.Proof.Universal.Codec
open Protocol RO

structure Pkt where
  query : Protocol.Query
  path : Unit → Merkle.Path query.height

def Pkt.expand (p : Pkt) : Packet := ⟨p.query,p.path ()⟩

structure Bundle where
  commits : List Commit
  packets : List Pkt

def Bundle.expand (b : Bundle) : Protocol.Transcript := ⟨b.commits,b.packets.map Pkt.expand⟩

end Uxn.ZK.Proof.Universal.Codec

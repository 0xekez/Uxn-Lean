import ZKVM.Proof.Serial.Commit
import ZKVM.Proof.Serial.Path

/-! The verifier reads the full structured argument before replaying
the oracle. Its public statement supplies the omitted suffixes. -/
namespace Uxn.ZK.Proof.Serial
open Protocol

def packet : Form Packet where
  put p := Form.nat.put p.position ++ Form.nat.put p.tree ++ Form.nat.put p.height ++
    (index p.height).put p.index ++ (path p.height).put p.path
  get xs := do
    let (position,xs) ← Form.nat.get xs
    let (tree,xs) ← Form.nat.get xs
    let (height,xs) ← Form.nat.get xs
    let (i,xs) ← (index height).get xs
    let (p,xs) ← (path height).get xs
    return (⟨⟨position,height,tree,i⟩,p⟩,xs)
  read p rest := by
    rcases p with ⟨⟨pos,h,t,i⟩,p⟩
    simp [List.append_assoc,Form.read]

theorem length_packet (p : Packet) :
    (packet.put p).length =
      p.position+p.tree+2*p.height+3+((path p.height).put p.path).length := by
  simp only [packet,List.length_append,Form.length_nat,length_index]
  omega

def transcript (label : Bits) : Form Transcript where
  put t := (commit label).many.put t.commits ++ packet.many.put t.packets
  get xs := do
    let (cs,xs) ← (commit label).many.get xs
    let (ps,xs) ← packet.many.get xs
    return (⟨cs,ps⟩,xs)
  read t rest := by simp [List.append_assoc,Form.read]

theorem length_transcript (label : Bits) (t : Transcript) :
    ((transcript label).put t).length =
      t.commits.length+1+(t.commits.map fun c => ((commit label).put c).length).sum +
      (t.packets.length+1+(t.packets.map fun p => (packet.put p).length).sum) := by
  simp only [transcript,List.length_append,Form.length_many]

end Uxn.ZK.Proof.Serial

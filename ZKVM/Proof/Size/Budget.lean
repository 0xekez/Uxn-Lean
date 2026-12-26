import ZKVM.Proof.Size.Tree
import ZKVM.Proof.Serial.Bytes
import ZKVM.Proof.Proximity.Calls

/-! An explicit byte cap for any collection of layers and picks.
It counts only data transmitted to the verifier. -/
namespace Uxn.ZK.Proof.Size.Cap
open Protocol
open private Proximity.sum_limit from ZKVM.Proof.Proximity.Calls

def header (c : Cap) (n : Nat) := c.extra+2*c.data+2*(3*n)+3

def opening (c : Cap) (n count : Nat) :=
  count+c.id+2*c.depth+3+(c.depth*Serial.chunkCost (3*n)+Serial.chunkCost c.leaf)

def bits (c : Cap) (n count picks : Nat) :=
  count+1+count*c.header n+(picks+1+picks*c.opening n count)

variable {n count picks : Nat} {c : Cap} {label : Bits} {ls : List Layer}

theorem Fits.commit {l : Layer} (ok : c.Fits n label l) :
    ((Serial.commit label).put l.commit).length ≤ c.header n := by
  rw [Serial.length_commit,Layer.commit,header]
  dsimp only
  rw [ok.root]
  have := ok.data
  have := ok.extra
  omega

theorem packet (ok : ∀ l ∈ ls, c.Fits n label l) (num : ls.length ≤ count) (p : Pick ls) :
    (Serial.packet.put p.packet).length ≤ c.opening n count := by
  have l := ok ls[p.position] (List.getElem_mem _)
  rw [Serial.length_packet,opening,Pick.packet]
  dsimp only
  have le := Serial.length_path (l.path p.index)
  have := Nat.mul_le_mul_right (Serial.chunkCost (3*n)) l.height
  have := l.height
  have := l.id
  have := p.position.isLt
  omega

theorem finish (ok : ∀ l ∈ ls, c.Fits n label l) (num : ls.length ≤ count)
    (ps : List (Pick ls)) (size : ps.length ≤ picks) :
    ((Serial.transcript label).put (Protocol.finish ls ps)).length ≤ c.bits n count picks := by
  rw [Serial.length_transcript,Protocol.finish,bits]
  simp only [List.length_map,List.map_map]
  exact Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add_right num _)
      ((Proximity.sum_limit _ _ (fun l mem => (ok l mem).commit)).trans (Nat.mul_le_mul_right _ num)))
    (Nat.add_le_add (Nat.add_le_add_right size _)
      ((Proximity.sum_limit _ _ (fun p _ => packet ok num p)).trans (Nat.mul_le_mul_right _ size)))

end Uxn.ZK.Proof.Size.Cap

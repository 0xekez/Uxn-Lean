import ZKVM.Transparent.Branch

/-! Read the authenticated leaf directly from the packet. For an
octet-aligned input and a single output block, neither input nor
digest needs a temporary Boolean list. -/
namespace Uxn.ZK.Transparent.Branch
open Proof.RO Proof.Seed
open private first first_eq from ZKVM.Transparent.Branch
open private Merkle.header from ZKVM.Proof.RO.NodeHash
open private Proof.Seed.Packed Proof.Seed.Packed.mk Proof.Seed.padBits Proof.Seed.pack
  Proof.Seed.batch Proof.Seed.tagged from ZKVM.Proof.Seed.Family
open private Proof.Seed.Align.bytes Proof.Seed.Align.bytes_eq from ZKVM.Transparent.Align
open private domain from ZKVM.Transparent.System

variable (n id : Nat) (small : n ≤ 512) (aligned : n%8 = 0)

private def startLeaf :=
  (false :: (Merkle.header ++ Code.bits n ++ Code.bits id ++ [false])).foldl
    Proof.Seed.pack (Proof.Seed.Packed.mk (Shake.update domain 1) 0 0)

private def fromBytes (s : Span) : Digest n :=
  toDigest (first n (Proof.Seed.padBits (Proof.Seed.Align.bytes (startLeaf n id) s.packed))) aligned

include small in
private theorem fromBytes_eq (s : Span) (whole : s.length%8 = 0) :
    (fromBytes n id aligned s).bits = publicHash.batch n (Merkle.frame n id (.leaf s.bits)) := by
  unfold fromBytes
  refine (toDigest_eq _ _).trans ((first_eq n small _).trans ?_)
  rw [Proof.Seed.Align.bytes_eq,s.unpack whole]
  have eq : false :: Merkle.frame n id (.leaf s.bits) =
      (false :: (Merkle.header ++ Code.bits n ++ Code.bits id ++ [false])) ++ s.bits := by
    simp [Merkle.frame,Merkle.Node.encode,List.append_assoc]
  simp only [publicHash,Proof.Seed.batch,if_pos (show n ≤ 2^32 by omega),
    Proof.Seed.tagged,eq,List.foldl_append]
  rfl

def leaf (s : Span) : Digest n :=
  if s.length%8 = 0 then fromBytes n id aligned s
  else ofBits (publicHash.batch n (Merkle.frame n id (.leaf s.bits))) (count ..) aligned

include small in
theorem leaf_eq (s : Span) :
    (leaf n id aligned s).bits = publicHash.batch n (Merkle.frame n id (.leaf s.bits)) := by
  unfold leaf
  split
  · exact fromBytes_eq n id small aligned s ‹_›
  · exact ofBits_eq ..

end Uxn.ZK.Transparent.Branch

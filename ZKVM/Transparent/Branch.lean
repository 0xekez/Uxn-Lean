import ZKVM.Transparent.Align
import ZKVM.Transparent.Span
import ZKVM.Transparent.Blocks

/-! A branch has a fixed frame prefix for the whole tree. Hash the two
digests in packed form and return the required prefix of the first
SHAKE block. Longer outputs are handled by the general evaluator. -/
namespace Uxn.ZK.Transparent.Branch
open Proof.Universal Proof.RO Proof.Seed
open Compact (unpack)
open private Proof.Seed.Packed Proof.Seed.Packed.mk Proof.Seed.padBits Proof.Seed.pack
  Proof.Seed.batch Proof.Seed.tagged Proof.Seed.select Proof.Seed.block
  from ZKVM.Proof.Seed.Family
open private Proof.Seed.Align.bytes Proof.Seed.Align.bytes_eq from ZKVM.Transparent.Align
open private domain from ZKVM.Transparent.System
open private Merkle.header from ZKVM.Proof.RO.NodeHash
open private Scale.byte from ZKVM.Proof.Universal.Scale.EntropyWord

structure Digest (n : Nat) where
  data : ByteArray
  size : data.size*8 = n

variable {n : Nat}

def Digest.bits (x : Digest n) := unpack x.data

theorem Digest.length (x : Digest n) : x.bits.length = n := by
  have h := Codec.Cursor.length_view (Codec.Cursor.mk x.data 0)
  simp only [Codec.Cursor.remaining,x.size,Nat.sub_zero] at h
  exact h

private def first (n : Nat) (ctx : Shake.Context) :=
  Span.mk ⟨Proof.Seed.block ctx 0,0⟩ n

private theorem first_eq (n : Nat) (small : n ≤ 512) (ctx : Shake.Context) :
    (first n ctx).bits =
      let data := Vector.ofFn fun j : Fin ((n+511)/512) => Proof.Seed.block ctx j.val
      List.ofFn fun i : Fin n => Proof.Seed.select (data.get ⟨i.val/512,by omega⟩) i.val := by
  have get {α : Type} {m : Nat} (f : Fin m → α) (j : Fin m) :
      (Vector.ofFn f).get j = f j := Vector.getElem_ofFn j.isLt
  simp only [first,Span.bits,Codec.Cursor.slice]
  apply congrArg List.ofFn
  funext i
  have lt : i.val < 512 := by omega
  simp only [get,Expanded.selected,Nat.mod_eq_of_lt lt,show i.val/512 = 0 by omega]
  simp only [Codec.Cursor.bit,Scale.tape,Scale.byte,zero_add]
  split <;> simp

def toDigest (s : Span) (aligned : s.length%8 = 0) : Digest s.length :=
  ⟨s.packed, by
    have h := Codec.Cursor.length_view (Codec.Cursor.mk s.packed 0)
    change (unpack s.packed).length = s.packed.size*8 - 0 at h
    rw [s.unpack aligned,Nat.sub_zero] at h
    simpa [Span.bits,Codec.Cursor.slice] using h.symm⟩

theorem toDigest_eq (s : Span) (aligned : s.length%8 = 0) :
    (toDigest s aligned).bits = s.bits := s.unpack aligned

open private Compact.store Compact.read Compact.read_store from ZKVM.Transparent.Tree

def ofBits (x : Bits) (len : x.length = n) (aligned : n%8 = 0) : Digest n :=
  ⟨(Compact.store x).2,by
    simp [Compact.store,ByteArray.size,len]
    omega⟩

theorem ofBits_eq (x : Bits) (len : x.length = n) (aligned : n%8 = 0) :
    (ofBits x len aligned).bits = x := by
  have h := Compact.read_store x
  change (ofBits x len aligned).bits.take x.length = x at h
  rwa [List.take_of_length_le (by rw [Digest.length,len])] at h

theorem count (n : Nat) (data : Bits) : (publicHash.batch n data).length = n := by
  rw [publicHash.correct]
  simp [Proof.Seed.digest]

structure Plan (n id : Nat) where
  hash : Digest n → Digest n → Digest n
  same : ∀ a b, (hash a b).bits = publicHash.batch n
    (Merkle.frame n id (.branch a.bits b.bits))

private def start (n id : Nat) :=
  (false :: (Merkle.header ++ Code.bits n ++ Code.bits id ++ (true :: Code.bits n))).foldl
    Proof.Seed.pack (Proof.Seed.Packed.mk (Shake.update domain 1) 0 0)

@[noinline] def plan (n id : Nat) (small : n ≤ 512) (aligned : n%8 = 0) : Plan n id :=
  let head := start n id
  ⟨fun a b => toDigest (first n (Proof.Seed.padBits
      (Proof.Seed.Align.bytes (Proof.Seed.Align.bytes head a.data) b.data))) aligned, by
    intro a b
    erw [toDigest_eq,first_eq n small,Proof.Seed.Align.bytes_eq,Proof.Seed.Align.bytes_eq]
    have frame : false :: Merkle.frame n id (.branch a.bits b.bits) =
        ((false :: (Merkle.header ++ Code.bits n ++ Code.bits id ++ (true :: Code.bits n))) ++
          a.bits) ++ b.bits := by
      simp [Merkle.frame,Merkle.Node.encode,a.length,List.append_assoc]
    simp only [publicHash,Proof.Seed.batch,if_pos (show n ≤ 2^32 by omega),
      Proof.Seed.tagged,frame,List.foldl_append]
    rfl⟩

end Uxn.ZK.Transparent.Branch

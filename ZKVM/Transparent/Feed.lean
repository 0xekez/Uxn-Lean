import ZKVM.Transparent.Words

/-! Absorb all eight bits of a field byte in one step. For a base leaf
at n=128 the framing prefix occupies three bits of the pending byte.
The byte table also works for any other prefix with this alignment. -/
namespace Uxn.ZK.Proof.Seed
open private Packed Packed.mk Packed.state Packed.used Packed.value pack padBits tagged
  block select batch from ZKVM.Proof.Seed.Family
open private Uxn.ZK.Transparent.domain from ZKVM.Transparent.System
open Uxn.ZK.Transparent (publicHash)
open Uxn.ZK.Transparent.Compact (unpack)
open Universal.Geometry
open RO (Merkle.Node)

namespace Octets

private def shifted (b : UInt8) : UInt8 × UInt8 :=
  let f := Logic.Codec.byte.encode b
  ((f 0).toUInt8 <<< 3 ||| ((f 1).toUInt8 <<< 4 ||| ((f 2).toUInt8 <<< 5 |||
    ((f 3).toUInt8 <<< 6 ||| (f 4).toUInt8 <<< 7))),
    (f 5).toUInt8 ||| ((f 6).toUInt8 <<< 1 ||| (f 7).toUInt8 <<< 2))

private def alphabet := Vector.ofFn (fun i : Fin 256 => shifted i.val.toUInt8)

@[inline] private def push (p : Packed) (b : UInt8) : Packed :=
  let x := alphabet[b.toNat]'b.toNat_lt
  Packed.mk (Shake.update (Packed.state p) (Packed.value p ||| x.1)) x.2 3

private theorem push_eq (c : Shake.Context) (a b : UInt8) :
    push (Packed.mk c a 3) b = (Serial.unpack b).foldl pack (Packed.mk c a 3) := by
  let f := Logic.Codec.byte.encode b
  have row : Serial.unpack b = [f 0,f 1,f 2,f 3,f 4,f 5,f 6,f 7] := rfl
  rw [row]
  simp [push,alphabet,shifted,pack,UInt8.or_assoc,f]

private def absorb (s : Packed) (v : ByteArray) :=
  if Packed.used s = 3 then v.data.foldl push s else (unpack v).foldl pack s

private theorem absorb_eq (s : Packed) (v : ByteArray) :
    absorb s v = (unpack v).foldl pack s := by
  unfold absorb unpack
  split
  · next h =>
    rw [← Array.foldl_toList]
    generalize v.data.toList = xs
    induction xs generalizing s with
    | nil => rfl
    | cons b xs ih =>
      rw [List.foldl_cons,List.flatMap_cons,List.foldl_append,ih _ rfl]
      cases s with
      | mk ctx val used =>
        change used = 3 at h
        subst used
        rw [push_eq]
  · rfl

private def start (n : Nat) : Packed :=
  (false :: RO.Merkle.frame (3*n) 0 (.leaf [])).foldl pack
    (Packed.mk (Shake.update Uxn.ZK.Transparent.domain 1) 0 0)

private def finish (p : Packed) (n : Nat) (bytes : ByteArray) (salt : Bits) :=
  let context := padBits (salt.foldl pack (absorb p bytes))
  let data := Vector.ofFn fun j : Fin ((3*n+511)/512) => block context j.val
  List.ofFn fun i : Fin (3*n) => select (data.get ⟨i.val / 512,by omega⟩) i.val

private theorem finish_eq (n : Nat) (small : 3*n ≤ 2^32) (bytes : ByteArray) (salt : Bits) :
    finish (start n) n bytes salt = publicHash.batch (3*n)
      (RO.Merkle.frame (3*n) 0 (.leaf (unpack bytes ++ salt))) := by
  have frame (d : Bits) : false :: RO.Merkle.frame (3*n) 0 (.leaf d) =
      (false :: RO.Merkle.frame (3*n) 0 (.leaf [])) ++ d := by
    simp [RO.Merkle.frame,RO.Merkle.Node.encode,List.append_assoc]
  simp only [Transparent.publicHash,batch,if_pos small,tagged,frame (unpack bytes ++ salt),
    List.foldl_append,finish,absorb_eq,start]

def fast (n : Nat) : Transparent.Compact.Hasher publicHash n where
  row := fun {c h k} v salt =>
    let w := (FieldAt c h).width
    if 3*n ≤ 2^32 ∧ 64*(w/64) = w then
      Universal.Scale.shrink (finish (start n) n (Transparent.Compact.words v (w/64)) salt)
    else (Transparent.Compact.basic publicHash n).row v salt
  exactRow := by
    intro c h k v salt
    dsimp only
    split
    · next hit =>
      rw [finish_eq _ hit.1,Transparent.Compact.words_eq _ _ hit.2]
      rfl
    · exact (Transparent.Compact.basic publicHash n).exactRow v salt

end Octets
end Uxn.ZK.Proof.Seed

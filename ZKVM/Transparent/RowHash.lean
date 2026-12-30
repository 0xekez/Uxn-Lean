import ZKVM.Transparent.Feed

/-! The two remaining salted layers have one and two extra bits
in their leaf frames. Fold packed bytes for those two alignments. -/
namespace Uxn.ZK.Proof.Seed
open private Packed Packed.mk Packed.state Packed.used Packed.value pack tagged batch
  from ZKVM.Proof.Seed.Family
open private Octets.finish Octets.absorb_eq from ZKVM.Transparent.Feed
open private Uxn.ZK.Transparent.domain from ZKVM.Transparent.System
open Uxn.ZK.Transparent
open Universal.Geometry
namespace RowHash

private def shifted (aux : Bool) (b : UInt8) : UInt8 × UInt8 :=
  let f := Logic.Codec.byte.encode b
  if aux then
    ((f 0).toUInt8 <<< 4 ||| ((f 1).toUInt8 <<< 5 ||| ((f 2).toUInt8 <<< 6 ||| (f 3).toUInt8 <<< 7)),
      (f 4).toUInt8 ||| ((f 5).toUInt8 <<< 1 ||| ((f 6).toUInt8 <<< 2 ||| (f 7).toUInt8 <<< 3)))
  else
    ((f 0).toUInt8 <<< 5 ||| ((f 1).toUInt8 <<< 6 ||| (f 2).toUInt8 <<< 7),
      (f 3).toUInt8 ||| ((f 4).toUInt8 <<< 1 ||| ((f 5).toUInt8 <<< 2 |||
        ((f 6).toUInt8 <<< 3 ||| (f 7).toUInt8 <<< 4))))

private def alphabet := Vector.ofFn fun i : Fin 256 =>
  (shifted true i.val.toUInt8,shifted false i.val.toUInt8)
private def used (aux : Bool) : UInt8 := if aux then 4 else 5

@[inline] private def push (aux : Bool) (s : Packed) (b : UInt8) : Packed :=
  let entry := alphabet[b.toNat]'b.toNat_lt
  let x := if aux then entry.1 else entry.2
  Packed.mk (Shake.update (Packed.state s) (Packed.value s ||| x.1)) x.2 (used aux)

private theorem push_eq (aux : Bool) (c : Shake.Context) (a b : UInt8) :
    push aux (Packed.mk c a (used aux)) b =
      (Serial.unpack b).foldl pack (Packed.mk c a (used aux)) := by
  let f := Logic.Codec.byte.encode b
  have row : Serial.unpack b = [f 0,f 1,f 2,f 3,f 4,f 5,f 6,f 7] := rfl
  rw [row]
  cases aux <;> simp [used,push,alphabet,shifted,pack,UInt8.or_assoc,f]

private theorem absorb (aux : Bool) (s : Packed) (b : ByteArray) (h : Packed.used s = used aux) :
    b.data.foldl (push aux) s = (Compact.unpack b).foldl pack s := by
  rw [← Array.foldl_toList,Compact.unpack]
  generalize b.data.toList = xs
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    rw [List.foldl_cons,List.flatMap_cons,List.foldl_append,ih _ rfl]
    cases s with
    | mk ctx val width =>
      change width = used aux at h
      subst width
      rw [push_eq]

private def feed (s : Packed) (b : ByteArray) :=
  if Packed.used s = 4 then b.data.foldl (push true) s
  else if Packed.used s = 5 then b.data.foldl (push false) s
  else (Compact.unpack b).foldl pack s

private theorem feed_eq (s : Packed) (b : ByteArray) :
    feed s b = (Compact.unpack b).foldl pack s := by
  unfold feed
  split
  · next h => exact absorb true s b h
  · split
    · next h => exact absorb false s b h
    · rfl

variable (n id : Nat)
private def start : Packed :=
  (false :: RO.Merkle.frame (3*n) id (.leaf [])).foldl pack
    (Packed.mk (Shake.update Uxn.ZK.Transparent.domain 1) 0 0)

private theorem same (small : 3*n ≤ 2^32) (b : ByteArray) (salt : Bits) :
    Octets.finish (feed (start n id) b) n ByteArray.empty salt =
      publicHash.batch (3*n) (RO.Merkle.frame (3*n) id (.leaf (Compact.unpack b ++ salt))) := by
  have frame (d : Bits) : false :: RO.Merkle.frame (3*n) id (.leaf d) =
      (false :: RO.Merkle.frame (3*n) id (.leaf [])) ++ d := by
    simp [RO.Merkle.frame,RO.Merkle.Node.encode,List.append_assoc]
  have empty : Compact.unpack ByteArray.empty = [] := rfl
  simp only [Transparent.publicHash,batch,if_pos small,tagged,frame (Compact.unpack b ++ salt),
    List.foldl_append,Octets.finish,Octets.absorb_eq,empty,List.foldl_nil,feed_eq,start]

variable {c h k : Nat} (v : Vector (Scalar c h) k) (salt : Bits)
def digest :=
  let w := (FieldAt c h).width
  if 3*n ≤ 2^32 ∧ 64*(w/64) = w then
    let bytes := Compact.words v (w/64)
    Universal.Scale.shrink (Octets.finish (feed (start n id) bytes) n ByteArray.empty salt)
  else Compact.leaf publicHash (3*n) id (Columns.encodeRow (FieldAt c h) v.get salt)

theorem digest_eq :
    digest n id v salt = Compact.leaf publicHash (3*n) id
      (Columns.encodeRow (FieldAt c h) v.get salt) := by
  unfold digest
  dsimp only
  split
  · next h =>
    rw [same n id h.1,Compact.words_eq _ _ h.2]
    rfl
  · rfl

end RowHash
end Uxn.ZK.Proof.Seed

import ZKVM.Transparent.Feed

/-! A branch frame can end at any offset within a byte. Tabulate the
two parts of a payload octet for each alignment, so the SHAKE state
can consume a pair of packed digests without expanding Boolean lists. -/
namespace Uxn.ZK.Proof.Seed.Align
open private Packed Packed.mk Packed.state Packed.used Packed.value pack from ZKVM.Proof.Seed.Family
open Uxn.ZK.Transparent.Compact (unpack)

private def parts (b : UInt8) : Fin 8 → UInt8 × UInt8 :=
  let f := Logic.Codec.byte.encode b
  fun i => match i.val with
  | 0 => ((f 0).toUInt8 ||| ((f 1).toUInt8 <<< 1 ||| ((f 2).toUInt8 <<< 2 ||| ((f 3).toUInt8 <<< 3 ||| ((f 4).toUInt8 <<< 4 ||| ((f 5).toUInt8 <<< 5 ||| ((f 6).toUInt8 <<< 6 ||| ((f 7).toUInt8 <<< 7))))))),0)
  | 1 => ((f 0).toUInt8 <<< 1 ||| ((f 1).toUInt8 <<< 2 ||| ((f 2).toUInt8 <<< 3 ||| ((f 3).toUInt8 <<< 4 ||| ((f 4).toUInt8 <<< 5 ||| ((f 5).toUInt8 <<< 6 ||| ((f 6).toUInt8 <<< 7)))))),(f 7).toUInt8)
  | 2 => ((f 0).toUInt8 <<< 2 ||| ((f 1).toUInt8 <<< 3 ||| ((f 2).toUInt8 <<< 4 ||| ((f 3).toUInt8 <<< 5 ||| ((f 4).toUInt8 <<< 6 ||| ((f 5).toUInt8 <<< 7))))),(f 6).toUInt8 ||| ((f 7).toUInt8 <<< 1))
  | 3 => ((f 0).toUInt8 <<< 3 ||| ((f 1).toUInt8 <<< 4 ||| ((f 2).toUInt8 <<< 5 ||| ((f 3).toUInt8 <<< 6 ||| ((f 4).toUInt8 <<< 7)))),(f 5).toUInt8 ||| ((f 6).toUInt8 <<< 1 ||| ((f 7).toUInt8 <<< 2)))
  | 4 => ((f 0).toUInt8 <<< 4 ||| ((f 1).toUInt8 <<< 5 ||| ((f 2).toUInt8 <<< 6 ||| ((f 3).toUInt8 <<< 7))),(f 4).toUInt8 ||| ((f 5).toUInt8 <<< 1 ||| ((f 6).toUInt8 <<< 2 ||| ((f 7).toUInt8 <<< 3))))
  | 5 => ((f 0).toUInt8 <<< 5 ||| ((f 1).toUInt8 <<< 6 ||| ((f 2).toUInt8 <<< 7)),(f 3).toUInt8 ||| ((f 4).toUInt8 <<< 1 ||| ((f 5).toUInt8 <<< 2 ||| ((f 6).toUInt8 <<< 3 ||| ((f 7).toUInt8 <<< 4)))))
  | 6 => ((f 0).toUInt8 <<< 6 ||| ((f 1).toUInt8 <<< 7),(f 2).toUInt8 ||| ((f 3).toUInt8 <<< 1 ||| ((f 4).toUInt8 <<< 2 ||| ((f 5).toUInt8 <<< 3 ||| ((f 6).toUInt8 <<< 4 ||| ((f 7).toUInt8 <<< 5))))))
  | _ => ((f 0).toUInt8 <<< 7,(f 1).toUInt8 ||| ((f 2).toUInt8 <<< 1 ||| ((f 3).toUInt8 <<< 2 ||| ((f 4).toUInt8 <<< 3 ||| ((f 5).toUInt8 <<< 4 ||| ((f 6).toUInt8 <<< 5 ||| ((f 7).toUInt8 <<< 6)))))))

private def alphabet :=
  Vector.ofFn fun k : Fin 8 => Vector.ofFn fun j : Fin 256 => parts j.val.toUInt8 k

@[inline] private def push (k : Fin 8) (s : Packed) (b : UInt8) :=
  let x := alphabet[k.val][b.toNat]'b.toNat_lt
  Packed.mk (Shake.update (Packed.state s) (Packed.value s ||| x.1)) x.2 k.val.toUInt8

private theorem push_eq (k : Fin 8) (c : Shake.Context) (a b : UInt8) :
    push k (Packed.mk c a k.val.toUInt8) b =
      (Serial.unpack b).foldl pack (Packed.mk c a k.val.toUInt8) := by
  let f := Logic.Codec.byte.encode b
  have row : Serial.unpack b = [f 0,f 1,f 2,f 3,f 4,f 5,f 6,f 7] := rfl
  rw [row]
  fin_cases k <;> simp [push,alphabet,parts,pack,UInt8.or_assoc,f]

private theorem align_eq (k : Fin 8) (v : ByteArray) (s : Packed)
    (h : Packed.used s = k.val.toUInt8) :
    v.data.foldl (push k) s = (unpack v).foldl pack s := by
  unfold unpack
  rw [← Array.foldl_toList]
  generalize v.data.toList = xs
  induction xs generalizing s with
  | nil => rfl
  | cons b xs ih =>
    rw [List.foldl_cons,List.flatMap_cons,List.foldl_append,ih _ rfl]
    cases s with
    | mk c a u =>
      change u = k.val.toUInt8 at h
      subst u
      rw [push_eq]

private def bytes (s : Packed) (v : ByteArray) :=
  if h : (Packed.used s).toNat < 8 then v.data.foldl (push ⟨_,h⟩) s
  else (unpack v).foldl pack s

private theorem bytes_eq (s : Packed) (v : ByteArray) : bytes s v = (unpack v).foldl pack s := by
  unfold bytes
  split
  · next h => exact align_eq ⟨_,h⟩ v s (by simp)
  · rfl

end Uxn.ZK.Proof.Seed.Align

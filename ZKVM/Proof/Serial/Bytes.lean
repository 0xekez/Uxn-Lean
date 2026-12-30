import ZKVM.Proof.Serial.Transcript
import ZKVM.Proof.Logic.Codec
import ZKVM.Proof.Protocol.Dispatch

/-! Pack the prefix code into bytes in least significant bit order.
Re-encoding checks the entire byte string, including padding bits. -/
namespace Uxn.ZK.Proof.Serial
open Logic Protocol

def digits (s : Bits) (i : Fin 8) := s[i.val]?.getD false

def octet (s : Bits) := Codec.byte.decode (digits s)

def unpack (b : UInt8) := List.ofFn (Codec.byte.encode b)

theorem unpack_octet (s : Bits) : unpack (octet s) = List.ofFn (digits s) :=
  congrArg List.ofFn ((Routing.equiv 8).symm_apply_apply (digits s))

theorem take_octet (s : Bits) : (unpack (octet s)).take s.length = s.take 8 := by
  rw [unpack_octet]
  apply List.ext_getElem
  · simp [min_comm]
  · intro i h k
    simp only [List.length_take,List.length_ofFn] at h
    have lt := (lt_min_iff.mp h).1
    rw [List.getElem_take,List.getElem_ofFn,List.getElem_take]
    simp [digits,lt]

def pack : Nat → Bits → List UInt8
  | 0, _ => []
  | n+1, s => octet s :: pack n (s.drop 8)

@[simp] theorem length_pack (n : Nat) (s : Bits) : (pack n s).length = n := by
  induction n generalizing s <;> simp [pack, *]

theorem unpack_pack (n : Nat) (s : Bits) (h : s.length ≤ 8*n) :
    ((pack n s).flatMap unpack).take s.length = s := by
  induction n generalizing s with
  | zero =>
    obtain rfl : s = [] := List.eq_nil_of_length_eq_zero (by omega)
    rfl
  | succ n ih =>
    have len : (unpack (octet s)).length = 8 := List.length_ofFn
    rw [pack,List.flatMap_cons,List.take_append,len,take_octet]
    have le : (s.drop 8).length ≤ 8*n := by rw [List.length_drop]; omega
    rw [← List.length_drop,ih _ le,List.take_append_drop]

private def packRev : Nat → Bits → List UInt8 → List UInt8
  | 0, _, acc => acc.reverse
  | n+1, s, acc => packRev n (s.drop 8) (octet s :: acc)

private theorem packRev_eq (n : Nat) (s : Bits) (acc : List UInt8) :
    packRev n s acc = acc.reverse ++ pack n s := by
  induction n generalizing s acc with
  | zero => simp [packRev,pack]
  | succ n ih => simp [packRev,pack,ih]

def packBytes (n : Nat) (s : Bits) := packRev n s []

@[csimp] theorem pack_eq : @pack = @packBytes := by
  funext n s
  simp [packBytes,packRev_eq]

def encode (label : Bits) (t : Transcript) : ByteArray :=
  let s := (transcript label).put t
  ⟨(pack ((s.length+7)/8) s).toArray⟩

def decode (label : Bits) (b : ByteArray) : Option Transcript := do
  let (t,_) ← (transcript label).get (b.data.toList.flatMap unpack)
  if (encode label t).data == b.data then some t else none

@[simp] theorem decode_encode (label : Bits) (t : Transcript) :
    decode label (encode label t) = some t := by
  let s := (transcript label).put t
  let w := (encode label t).data.toList.flatMap unpack
  have ok : w.take s.length = s := by
    simp only [w,encode,List.toList_toArray]
    exact unpack_pack _ s (by unfold s; omega)
  have eq : (transcript label).get w = some (t,w.drop s.length) := by
    have split := List.take_append_drop s.length w
    rw [ok] at split
    have e := (transcript label).read t (w.drop s.length)
    rwa [show (transcript label).put t = s from rfl,split] at e
  unfold decode
  rw [eq]
  simp

theorem size_encode (label : Bits) (t : Transcript) :
    (encode label t).size = (((transcript label).put t).length+7)/8 := by
  simp [encode,ByteArray.size]

end Uxn.ZK.Proof.Serial

/-! The byte interface to the whole-execution argument. Neither
parsing nor the verifier has access to stdin. -/
namespace Uxn.ZK.Proof.Whole
open Protocol

def receipt (x : PublicInput) (reply : PublicOutput × Transcript) : Receipt :=
  ⟨reply.1,Serial.encode (statement (x,reply.1)) reply.2⟩

end Uxn.ZK.Proof.Whole

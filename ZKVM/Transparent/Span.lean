import ZKVM.Transparent.Lanes
import ZKVM.Transparent.Feed

/-! A view of a Rice-coded field in the serialized proof. Its first bit
can be at any offset in the containing byte. Combine adjacent bytes to
extract full octets without allocating the intervening Boolean lists. -/
namespace Uxn.ZK.Transparent
open Proof.Universal

structure Span where
  cursor : Codec.Cursor
  length : Nat

namespace Span
open private Lanes.pack Lanes.octet Lanes.bit from ZKVM.Transparent.Lanes
open private Scale.byte from ZKVM.Proof.Universal.Scale.EntropyWord

def bits (s : Span) : Bits := s.cursor.slice s.length

@[inline] private def byte (b : @& ByteArray) (p : Nat) : UInt8 :=
  let lo := Scale.byte b (p/8)
  let hi := Scale.byte b (p/8+1)
  ((lo.toNat >>> (p%8)) ||| (hi.toNat <<< (8-p%8))).toUInt8

private theorem bit (b : ByteArray) (p : Nat) (j : Fin 8) :
    (byte b p).toNat.testBit j.val =
      (Scale.byte b ((p+j.val)/8)).toNat.testBit ((p+j.val)%8) := by
  simp only [byte]
  rw [show ∀ k : Nat, k.toUInt8.toNat = k%2^8 from fun _ => rfl,Nat.testBit_mod_two_pow,decide_eq_true j.isLt,Bool.true_and,
    Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  by_cases h : j.val ≥ 8-p%8
  · have endBit := Nat.testBit_lt_two_pow (x := (Scale.byte b (p/8)).toNat)
      ((Scale.byte b (p/8)).toNat_lt.trans_le
        (Nat.pow_le_pow_right (by decide : 0 < 2) (show 8 ≤ p%8+j.val by omega)))
    rw [decide_eq_true h,endBit,Bool.false_or,Bool.true_and,
      show (p+j.val)/8 = p/8+1 by omega,show (p+j.val)%8 = j.val-(8-p%8) by omega]
  · rw [decide_eq_false h,Bool.false_and,Bool.or_false,show (p+j.val)/8 = p/8 by omega,
      show (p+j.val)%8 = p%8+j.val by omega]

/-- Shift within a two-byte register so the zero offset case uses
the same operation as every other alignment. -/
@[inline] private def shift (b : @& ByteArray) (i : Nat) (r : UInt16) : UInt8 :=
  let lo := (Scale.byte b i).toUInt16
  let hi := (Scale.byte b (i+1)).toUInt16
  ((lo ||| (hi <<< 8)) >>> r).toUInt8

private theorem shift_eq (b : ByteArray) (p j : Nat) :
    shift b (p/8+j) (p%8).toUInt16 = byte b (p+8*j) := by
  apply UInt8.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases lt : i < 8
  · rw [bit _ _ ⟨i,lt⟩]
    simp only [shift,UInt16.toNat_toUInt8,Nat.testBit_mod_two_pow,decide_eq_true lt,
      Bool.true_and,UInt16.toNat_shiftRight,Nat.testBit_shiftRight,UInt16.toNat_or,
      Nat.testBit_or,UInt16.toNat_shiftLeft,Nat.testBit_shiftLeft,UInt8.toNat_toUInt16,
      UInt16.toNat_ofNat,UInt16.toNat_ofNat']
    rw [show p%8%2^16%16 = p%8 by omega]
    norm_num
    by_cases hi : 8 ≤ p%8+i
    · have zero := Nat.testBit_lt_two_pow (x := (Scale.byte b (p/8+j)).toNat)
        ((Scale.byte b (p/8+j)).toNat_lt.trans_le (Nat.pow_le_pow_right (by decide) hi))
      simp [zero,hi,show p%8+i < 16 by omega,
        show (p+8*j+i)/8 = p/8+j+1 by omega,show (p+8*j+i)%8 = p%8+i-8 by omega]
    · simp [hi,show (p+8*j+i)/8 = p/8+j by omega,show (p+8*j+i)%8 = p%8+i by omega]
  · have outside (v : UInt8) : v.toNat.testBit i = false :=
      Nat.testBit_lt_two_pow (v.toNat_lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [outside,outside]

private def raw (s : Span) : ByteArray :=
  let b := s.cursor.bytes
  let start := s.cursor.pos/8
  let r := (s.cursor.pos%8).toUInt16
  ⟨Array.ofFn fun j : Fin (s.length/8) => shift b (start+j.val) r⟩

private theorem raw_eq (s : Span) (aligned : s.length%8 = 0) :
    raw s = Lanes.pack s.bits := by
  apply ByteArray.ext
  apply Array.ext
  · simp only [raw,Lanes.pack,Array.size_ofFn,List.size_toArray,bits,Codec.Cursor.slice,
      List.length_ofFn]
    omega
  intro i hi hj
  simp only [raw,Lanes.pack,Array.getElem_ofFn,shift_eq]
  apply UInt8.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases lt : j < 8
  · rw [bit _ _ ⟨j,lt⟩,Lanes.bit _ _ ⟨j,lt⟩,List.getElem?_toArray]
    have ok : 8*i+j < s.bits.length := by
      simp only [raw,Array.size_ofFn] at hi
      simp only [bits,Codec.Cursor.slice,List.length_ofFn]
      omega
    rw [List.getElem?_eq_getElem ok]
    simp only [bits,Codec.Cursor.slice,List.getElem_ofFn,Option.getD_some,Codec.Cursor.bit,
      Nat.add_assoc,Scale.byte]
    split <;> simp
  · have outside (b : UInt8) : b.toNat.testBit j = false :=
      Nat.testBit_lt_two_pow (b.toNat_lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [outside,outside]

def packed (s : Span) := if s.length%8 = 0 then raw s else Lanes.pack s.bits

theorem packed_eq (s : Span) : packed s = Lanes.pack s.bits := by
  unfold packed
  split
  · exact raw_eq s ‹_›
  · rfl

theorem unpack (s : Span) (aligned : s.length%8 = 0) :
    Compact.unpack s.packed = s.bits := by
  have size : s.packed.size*8 = s.length := by
    simp only [packed,if_pos aligned,raw,ByteArray.size,Array.size_ofFn]
    omega
  let w := Codec.Cursor.mk s.packed 0
  have same : w.slice s.length = Compact.unpack s.packed := by
    have h : w.remaining = s.length := by simp only [w,Codec.Cursor.remaining,size,Nat.sub_zero]
    rw [Codec.Cursor.slice_eq _ _ h.ge,List.take_of_length_le (by rw [Codec.Cursor.length_view,h])]
    rfl
  rw [← same]
  apply List.ext_getElem
  · simp [bits,Codec.Cursor.slice]
  intro i hi hj
  have range : i < s.length := by simpa [bits,Codec.Cursor.slice] using hj
  have ht := Lanes.tape s.bits i
  rw [← packed_eq,List.getElem?_eq_getElem hj,Option.getD_some] at ht
  simp only [Codec.Cursor.slice,List.getElem_ofFn]
  rw [← ht]
  have lt : i / 8 < s.packed.size := by omega
  simp only [w,Codec.Cursor.bit,Scale.tape,Scale.byte,Nat.zero_add,dif_pos lt]

end Span
end Uxn.ZK.Transparent

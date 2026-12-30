import ZKVM.Transparent.Slices

/-! A row of tower elements as a contiguous little-endian byte string.
Use the packed coefficient writer only when it preserves the exact length. -/
namespace Uxn.ZK.Transparent.Compact
open Proof.Universal
open Proof.Universal.Geometry
open Proof.Segmented
open private Proof.Segmented.Packed.write Proof.Segmented.Packed.write_size
  Proof.Segmented.Packed.write_append Proof.Segmented.Packed.lanes_write
  from ZKVM.Proof.Segmented.Coefficients.Packed
open private Scale.lanes_bit Scale.lanes Scale.byte from ZKVM.Proof.Universal.Scale.EntropyWord

def unpack (b : ByteArray) := b.data.toList.flatMap Proof.Serial.unpack

theorem unpack_append (a b : ByteArray) : unpack (a ++ b) = unpack a ++ unpack b := by
  simp [unpack]

private theorem word_eq {w : Nat} (x : BitVec w) (t : Nat) (align : 64*t = w) :
    unpack (Proof.Segmented.Packed.write t x.toNat ByteArray.empty) =
      List.ofFn (fun i : Fin w => x.getLsbD i.val) := by
  let v := Proof.Segmented.Packed.write t x.toNat ByteArray.empty
  have size : v.size*8 = w := by
    unfold v
    rw [Proof.Segmented.Packed.write_size,show ByteArray.empty.size = 0 from rfl]
    omega
  have raw : Scale.lanes v 0 t = x.toNat := by
    simpa using Proof.Segmented.Packed.lanes_write t x.toNat ByteArray.empty ByteArray.empty (align.symm ▸ x.isLt)
  have view : (Codec.Cursor.mk v 0).slice w = unpack v := by
    rw [Codec.Cursor.slice_eq _ _ (by simp [Codec.Cursor.remaining,size])]
    apply List.take_of_length_le
    simp [Codec.Cursor.remaining,size]
  rw [← show (Codec.Cursor.mk (Proof.Segmented.Packed.write t x.toNat ByteArray.empty) 0).slice w = _ from view]
  apply congrArg List.ofFn
  funext i
  have bit := Scale.lanes_bit v 0 t i.val (i.isLt.trans_le align.ge)
  rw [raw,Nat.mul_zero,zero_add] at bit
  change (Codec.Cursor.mk v 0).bit i.val = x.toNat.testBit i.val
  rw [bit]
  have lt : i.val/8 < v.size := by omega
  simp only [Codec.Cursor.bit,Scale.tape,Scale.byte,zero_add,dif_pos lt]

private theorem append_word {w : Nat} (x : BitVec w) (t : Nat)
    (align : 64*t = w) (b : ByteArray) :
    unpack (Proof.Segmented.Packed.write t x.toNat b) = unpack b ++ List.ofFn (fun i : Fin w => x.getLsbD i.val) := by
  rw [← word_eq x t align,← unpack_append,← Proof.Segmented.Packed.write_append]
  simp

variable {c h k : Nat} (v : Vector (Scalar c h) k)

def words (t : Nat) :=
  (List.finRange k).foldl (fun b j => Proof.Segmented.Packed.write t (v.get j).toNat b)
    (ByteArray.emptyWithCapacity (k*t*8))

theorem words_eq (t : Nat) (align : 64*t = (FieldAt c h).width) :
    unpack (words v t) = Proof.Columns.block (fun i => (FieldAt c h).write (v.get i)) := by
  have h (xs : List (Fin k)) (b : ByteArray) :
      unpack (xs.foldl (fun b j => Proof.Segmented.Packed.write t (v.get j).toNat b) b) =
        unpack b ++ xs.flatMap (fun i => (FieldAt c h).write (v.get i)) := by
    induction xs generalizing b with
    | nil => simp
    | cons j xs ih =>
      rw [List.foldl_cons,ih,append_word (v.get j) _ align,List.append_assoc,List.flatMap_cons]
      rfl
  rw [words,h,Proof.Columns.block]
  rfl

end Uxn.ZK.Transparent.Compact

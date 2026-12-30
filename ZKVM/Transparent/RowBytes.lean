import ZKVM.Transparent.Words

/-! Serialize a requested base row using the same little-endian word
writer as the commitment. Expand its octets directly onto the salt
instead of allocating and concatenating a bit list per field element. -/
namespace Uxn.ZK.Transparent.RowBytes
open Proof.Universal Proof.Universal.Geometry
open Proof.Universal.Streaming (Opening Setup)
open Proof.Segmented (Columns)
open private Proof.Segmented.Gather.lookup from ZKVM.Proof.Segmented.Finish
open private Codec.Cursor.Octets.prepend Codec.Cursor.Octets.prepend_eq
  from ZKVM.Proof.Universal.Codec.Octets

private def prepend (b : ByteArray) (salt : Bits) :=
  b.data.foldr Codec.Cursor.Octets.prepend salt

private theorem prepend_eq (b : ByteArray) (salt : Bits) :
    prepend b salt = Compact.unpack b ++ salt := by
  have all (xs : List UInt8) :
      xs.foldr Codec.Cursor.Octets.prepend salt = xs.flatMap Proof.Serial.unpack ++ salt := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      rw [List.foldr_cons,Codec.Cursor.Octets.prepend_eq,ih,List.flatMap_cons,List.append_assoc]
      rfl
  simpa [prepend,Compact.unpack] using all b.data.toList

variable {c h k : Nat} (v : Vector (Scalar c h) k)

@[noinline] def encode (salt : Bits) :=
  let w := (FieldAt c h).width
  if 64*(w/64) = w then prepend (Compact.words v (w/64)) salt
  else Proof.Columns.encodeRow (FieldAt c h) v.get salt

theorem encode_eq (salt : Bits) :
    encode v salt = Proof.Columns.encodeRow (FieldAt c h) v.get salt := by
  dsimp only [encode]
  split
  · next aligned =>
    rw [prepend_eq,Compact.words_eq _ _ aligned]
    rfl
  · rfl

variable (n : Nat) (p : Setup c h) (x : Columns c h k)
  (salt : Point h → Bits) (d : Compact.Nodes (h+4)) (label : Bits) (xs : List (Opening p x.unpack))

def base :=
  let bank := xs.foldl (fun m o => m.insert (Adjacent.index (h := h+4) o.point).val o)
    (∅ : Std.HashMap Nat (Opening p x.unpack))
  Compact.publish publicHash n 0 d
    (fun i => encode (Proof.Segmented.Gather.lookup p x bank i) (salt i))
    (scalarExtra n c h) label []

theorem base_eq : base n p x salt d label xs = Compact.base publicHash n p x salt d label xs := by
  simp only [base,Compact.base,Compact.cached,encode_eq]

end Uxn.ZK.Transparent.RowBytes

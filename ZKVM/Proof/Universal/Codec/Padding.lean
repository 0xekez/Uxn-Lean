import ZKVM.Proof.Universal.Codec.Cursor

/-! Check the final padding directly instead of re-encoding all packets.
A canonical byte string has at most seven trailing zero bits. -/
namespace Uxn.ZK.Proof.Universal.Codec.Cursor
open Serial

private theorem octet_append (x y : Bits) (len : x.length = 8) :
    octet (x ++ y) = octet x := by
  apply congrArg Logic.Codec.byte.decode
  funext i
  simp only [digits,List.getElem?_append_left (by rw [len]; exact i.isLt : i.val < x.length)]

private theorem octet_unpack (b : UInt8) : octet (unpack b) = b := by
  have eq : digits (unpack b) = Logic.Codec.byte.encode b := by
    funext i
    have lt : i.val < (unpack b).length := by rw [length_unpack]; exact i.isLt
    rw [digits,List.getElem?_eq_getElem lt]
    simp only [unpack,List.getElem_ofFn,Option.getD_some]
  rw [octet,eq,Logic.Codec.roundtrip]

private theorem repack (xs : List UInt8) : pack xs.length (xs.flatMap unpack) = xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [List.length_cons,List.flatMap_cons,pack,octet_append _ _ (length_unpack b),
      octet_unpack,show (unpack b ++ xs.flatMap unpack).drop 8 = xs.flatMap unpack
        from (length_unpack b) ▸ List.drop_left,ih]

private theorem octet_pad (x : Bits) (n : Nat) :
    octet (x ++ List.replicate n false) = octet x := by
  apply congrArg Logic.Codec.byte.decode
  funext i
  unfold digits
  by_cases lt : i.val < x.length
  · rw [List.getElem?_append_left lt]
  · rw [List.getElem?_append_right (by omega : x.length ≤ i.val),
      List.getElem?_eq_none (by omega : x.length ≤ i.val)]
    simp [List.getElem?_replicate]
    split <;> rfl

private theorem pack_pad (d : Nat) (s : Bits) (n : Nat) :
    pack d (s ++ List.replicate n false) = pack d s := by
  induction d generalizing s n with
  | zero => rfl
  | succ d ih =>
    rw [pack,pack,octet_pad,List.drop_append,List.drop_replicate,ih]

def padded (w : Cursor) : Bool :=
  w.remaining < 8 && w.slice w.remaining == List.replicate w.remaining false

theorem padded_iff (w : Cursor) :
    padded w = true ↔ ∃ n < 8, w.view = List.replicate n false := by
  simp only [padded,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  rw [slice_eq w _ le_rfl,← length_view,List.take_length]
  constructor
  · intro e
    exact ⟨_,e⟩
  · rintro ⟨n,h,e⟩
    rw [e,List.length_replicate]
    exact ⟨h,rfl⟩

theorem canonical (b : ByteArray) (s : Bits) (v : Cursor)
    (prefix_eq : b.data.toList.flatMap unpack = s ++ v.view) (end_ok : padded v = true) :
    ByteArray.mk (pack ((s.length+7)/8) s).toArray = b := by
  obtain ⟨n,small,tail⟩ := (padded_iff v).mp end_ok
  rw [tail] at prefix_eq
  have len := congrArg List.length prefix_eq
  rw [unpack_length,List.length_append,List.length_replicate] at len
  apply ByteArray.ext
  apply Array.toList_inj.mp
  change (pack _ _).toArray.toList = _
  rw [List.toList_toArray,show (s.length+7)/8 = b.data.toList.length by omega,
    ← pack_pad _ s n,← prefix_eq,repack]

theorem complete (s : Bits) :
    ∃ n < 8, (pack ((s.length+7)/8) s).flatMap unpack = s ++ List.replicate n false := by
  let d := (s.length+7)/8
  let n := 8*d-s.length
  have len : (s ++ List.replicate n false).length = 8*d := by
    rw [List.length_append,List.length_replicate]; unfold n d; omega
  have eq := unpack_pack d (s ++ List.replicate n false) len.le
  rw [pack_pad,List.take_of_length_le (by rw [unpack_length,length_pack,len]; omega)] at eq
  exact ⟨n,by unfold n d; omega,eq⟩

end Uxn.ZK.Proof.Universal.Codec.Cursor

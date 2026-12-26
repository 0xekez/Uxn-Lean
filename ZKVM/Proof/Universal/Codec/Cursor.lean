import ZKVM.Proof.Universal.Codec.Types

/-! A bit cursor into a packed receipt. Only `view`, used in proofs,
expands the entire byte array. -/
namespace Uxn.ZK.Proof.Universal.Codec

structure Cursor where
  bytes : ByteArray
  pos : Nat

namespace Cursor

def view (w : Cursor) := (w.bytes.data.toList.flatMap Serial.unpack).drop w.pos
def skip (w : Cursor) (n : Nat) : Cursor := ⟨w.bytes,w.pos+n⟩
def remaining (w : Cursor) := w.bytes.size*8-w.pos

@[simp] theorem view_skip (w : Cursor) (n : Nat) : (w.skip n).view = w.view.drop n := by
  simp only [view,skip,List.drop_drop]

@[simp] theorem skip_skip (w : Cursor) (n m : Nat) : (w.skip n).skip m = w.skip (n+m) := by
  simp only [skip,Nat.add_assoc]

@[simp] theorem skip_zero (w : Cursor) : w.skip 0 = w := rfl

@[simp] theorem length_unpack (x : UInt8) : (Serial.unpack x).length = 8 := List.length_ofFn

theorem unpack_length (xs : List UInt8) :
    (xs.flatMap Serial.unpack).length = xs.length*8 := by
  induction xs with
  | nil => rfl
  | cons b xs ih => rw [List.flatMap_cons,List.length_append,length_unpack,ih,List.length_cons]; omega

@[simp] theorem length_view (w : Cursor) : w.view.length = w.remaining := by
  simp only [view,List.length_drop,unpack_length,Array.length_toList,remaining,ByteArray.size]

@[simp] theorem remaining_skip (w : Cursor) (n : Nat) :
    (w.skip n).remaining = w.remaining - n := by
  unfold skip remaining
  dsimp
  omega

@[inline] def bit (w : Cursor) (i : Nat) : Bool :=
  let j := w.pos+i
  if lt : j/8 < w.bytes.size then w.bytes[j/8].toNat.testBit (j%8) else false

private theorem unpack_get (xs : List UInt8) (j : Nat) (lt : j < xs.length*8) :
    (xs.flatMap Serial.unpack)[j]?.getD false =
      (xs[j/8]'(by omega)).toNat.testBit (j%8) := by
  induction xs generalizing j with
  | nil => simp at lt
  | cons b xs ih =>
    rw [List.flatMap_cons]
    by_cases small : j < 8
    · rw [List.getElem?_append_left (by simpa using small : j < (Serial.unpack b).length)]
      rw [List.getElem?_eq_getElem (by simpa using small : j < (Serial.unpack b).length)]
      simp only [Serial.unpack,List.getElem_ofFn,Option.getD_some,
        Nat.div_eq_of_lt small,Nat.mod_eq_of_lt small,List.getElem_cons_zero]
      rfl
    · rw [List.length_cons] at lt
      rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt small :
          (Serial.unpack b).length ≤ j),length_unpack,ih _ (by omega)]
      simp only [show j/8 = (j-8)/8+1 by omega,List.getElem_cons_succ,
        show (j-8)%8 = j%8 by omega]

theorem bit_eq (w : Cursor) (i : Nat) (lt : i < w.remaining) :
    w.bit i = w.view[i]?.getD false := by
  have fit : w.pos+i < w.bytes.size*8 := by unfold remaining at lt; omega
  have ok : w.pos+i < w.bytes.data.toList.length*8 := by simpa only [Array.length_toList,ByteArray.size] using fit
  simp only [bit,dif_pos (show (w.pos+i)/8 < w.bytes.size by omega),
    view,List.getElem?_drop,unpack_get _ _ ok,Array.getElem_toList]
  rfl

def slice (w : Cursor) (n : Nat) := List.ofFn (fun i : Fin n => w.bit i.val)

theorem slice_eq (w : Cursor) (n : Nat) (lt : n ≤ w.remaining) :
    w.slice n = w.view.take n := by
  apply List.ext_getElem
  · simp only [slice,List.length_ofFn,List.length_take,length_view,min_eq_left lt]
  · intro j p q
    simp only [slice,List.getElem_ofFn,List.getElem_take]
    have small : j < w.view.length := by rw [List.length_take] at q; omega
    rw [bit_eq _ _ (by rwa [← length_view]),List.getElem?_eq_getElem small]
    rfl

theorem consume (w : Cursor) (x rest : Bits) (eq : w.view = x ++ rest) :
    x.length ≤ w.remaining ∧ w.slice x.length = x ∧ (w.skip x.length).view = rest := by
  have le : x.length ≤ w.remaining := by rw [← length_view,eq,List.length_append]; omega
  exact ⟨le,by rw [slice_eq w _ le,eq,List.take_left],by rw [view_skip,eq,List.drop_left]⟩

theorem split (w : Cursor) (n : Nat) (lt : n ≤ w.remaining) :
    w.view = w.slice n ++ (w.skip n).view := by
  rw [slice_eq _ _ lt,view_skip,List.take_append_drop]

end Cursor
end Uxn.ZK.Proof.Universal.Codec

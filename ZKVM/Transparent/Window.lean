import ZKVM.Proof.Segmented.Coefficients.Packed

/-! An addressable block of field scalars. Each scalar occupies a whole
number of 64-bit lanes, even for non-aligned fields. The read theorem
also covers a block cut from the middle of a column. -/
namespace Uxn.ZK.Transparent.Window
open Proof.Segmented
open private Packed.write Packed.write_size Packed.write_append Packed.read Packed.read_write
  from ZKVM.Proof.Segmented.Coefficients.Packed

variable {w m : Nat}

private def store (n : Nat) (xs : List (BitVec w)) (a : ByteArray) :=
  xs.foldl (fun b x => Packed.write n x.toNat b) a

private theorem append (n : Nat) (xs : List (BitVec w)) (a b : ByteArray) :
    store n xs (a ++ b) = a ++ store n xs b := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    simp only [store,List.foldl_cons,Packed.write_append]
    exact ih _

private theorem read (n : Nat) (xs : List (BitVec w)) (a : ByteArray)
    (i : Nat) (hi : i < xs.length) (fit : w ≤ 64*n) :
    Packed.read w n (store n xs a) (a.size+i*(8*n)) = xs[i] := by
  induction xs generalizing a i with
  | nil => simp at hi
  | cons x xs ih =>
    change Packed.read w n (store n xs (Packed.write n x.toNat a)) _ = _
    cases i with
    | zero =>
      have tail : store n xs (Packed.write n x.toNat a) =
          Packed.write n x.toNat a ++ store n xs .empty := by
        simpa using append n xs (Packed.write n x.toNat a) .empty
      rw [tail,Nat.zero_mul,Nat.add_zero,Packed.read_write _ _ _ _ fit]
      rfl
    | succ i =>
      rw [List.getElem_cons_succ,Nat.succ_mul,← Nat.add_assoc,
        Nat.add_right_comm,← Packed.write_size]
      exact ih _ _ _

/-- Keeping the payload in a data constructor is important here.
An array of functions can delay an entire column until each lookup. -/
inductive Block (w m : Nat) where
  | dense (v : Vector (BitVec w) m)
  | packed (data : ByteArray)

def Block.get (b : Block w m) (i : Fin m) : BitVec w :=
  match b with
  | .dense v => v[i.val]
  | .packed data =>
    let n := (w+63)/64
    Packed.read w n data (i.val*(8*n))

@[noinline] def save (pack : Bool) (v : Vector (BitVec w) m) : Block w m :=
  if pack then
    let n := (w+63)/64
    .packed (store n v.toList (.emptyWithCapacity (m*(8*n))))
  else .dense v

@[simp] theorem load (pack : Bool) (v : Vector (BitVec w) m) (i : Fin m) :
    (save pack v).get i = v[i.val] := by
  unfold save
  split
  · rw [Block.get]
    let n := (w+63)/64
    have h := read n v.toList (.emptyWithCapacity (m*(8*n))) i.val
      (by simp) (by unfold n; omega)
    simpa [show (ByteArray.emptyWithCapacity (m*(8*n))).size = 0 from rfl] using h
  · rfl

def Block.payloadBytes : Block w m → Nat
  | .dense _ => 0
  | .packed data => data.size

private theorem store_size (n : Nat) (xs : List (BitVec w)) (a : ByteArray) :
    (store n xs a).size = a.size + xs.length*(8*n) := by
  induction xs generalizing a with
  | nil => simp [store]
  | cons x xs ih =>
    change (store n xs (Packed.write n x.toNat a)).size = _
    rw [ih,Packed.write_size,List.length_cons,Nat.succ_mul xs.length]
    omega

theorem packed_size (v : Vector (BitVec w) m) :
    (save true v).payloadBytes = m*(8*((w+63)/64)) := by
  simp only [save,if_true,Block.payloadBytes,store_size,Vector.length_toList]
  exact Nat.zero_add _

end Uxn.ZK.Transparent.Window

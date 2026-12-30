import ZKVM.Proof.Segmented.Coefficients.Packed

/-! Packed columns store the low subtree first, whereas numeric coset
coordinates give the least significant bit first. Compute the byte offset
once per row and use it across all the columns. -/
namespace Uxn.ZK.Proof.Segmented.Packed
open Universal.Geometry hiding expand
open Uxn.ZK.Proof.Additive (Table)
open private read expand from ZKVM.Proof.Segmented.Coefficients.Packed
open private Coset.child Coset.child_row Coset.children from ZKVM.Proof.Universal.Coset

private def walk : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, a => a
  | d+1, i, len, a =>
    let half := len / 2
    walk d (i / 2) half (if i % 2 = 0 then a else a+half)

private theorem walk_eq (w n : Nat) (bs : ByteArray) (d : Nat) (i : Fin (2^d)) (len a : Nat) :
    read w n bs (walk d i.val len a) = (expand w n bs d a len).get (Coset.addr d i) := by
  induction d generalizing a len with
  | zero => rfl
  | succ d ih =>
    obtain ⟨b,i,rfl⟩ := Coset.children i
    have q : (Coset.child b i).val / 2 = i.val := by
      cases b <;> simp [Coset.child]
      omega
    rw [walk,q,expand,Coset.child_row,Table.get_pair]
    cases b <;> simp [Coset.child,ih]

def offset (w d : Nat) (i : Fin (2^d)) : Nat :=
  walk d i.val (2^d*(8*((w+63)/64))) 0

@[inline] def load (w off : Nat) (bs : @& ByteArray) : BitVec w :=
  read w ((w+63)/64) bs off

variable {w d : Nat}

theorem load_eq (bs : ByteArray) (i : Fin (2^d)) (sz : bs.size = 2^d*(8*((w+63)/64))) :
    load w (offset w d i) bs = (unpack w d bs).get (Coset.addr d i) := by
  rw [load,offset,walk_eq,unpack,sz]

@[simp] theorem load_pack (t : Table (BitVec w) d) (i : Fin (2^d)) :
    load w (offset w d i) (pack t) = t.get (Coset.addr d i) := by
  rw [load_eq _ _ (size_pack t),unpack_pack]

end Uxn.ZK.Proof.Segmented.Packed

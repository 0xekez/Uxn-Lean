import ZKVM.Proof.Segmented.Coefficients.Packed

/-! A narrow store for transformed witness columns. Only the values
actually being saved determine their width. The decoder restores the
full field representation, including in the case of a zero column. -/
namespace Uxn.ZK.Transparent.Spectrum
open Proof.Universal
open Proof.Additive (Table)
open Proof.Segmented
open private Packed.store Packed.store_size
  Packed.store_append Packed.octets_store
  from ZKVM.Proof.Segmented.Coefficients.Packed
open private Scale.octets from ZKVM.Proof.Universal.Scale.EntropyWord

variable {w d : Nat}

def peak : {d : Nat} → Table (BitVec w) d → Nat
  | _, .one x => x.toNat
  | _, .pair a b => max (peak a) (peak b)

private def pack (n : Nat) : {d : Nat} → Table (BitVec w) d → ByteArray → ByteArray
  | _, .one x, a => Packed.store n x.toNat.toUInt64 a
  | _, .pair l r, a => pack n r (pack n l a)

private theorem size (n : Nat) (t : Table (BitVec w) d) (a : ByteArray) :
    (pack n t a).size = a.size + 2^d*n := by
  induction t generalizing a with
  | one => simp [pack,Packed.store_size]
  | pair _ _ l r => rw [pack,r,l,pow_succ]; ring

private theorem append (n : Nat) (t : Table (BitVec w) d) (a b : ByteArray) :
    pack n t (a ++ b) = a ++ pack n t b := by
  induction t generalizing b with
  | one => rw [pack,pack,Packed.store_append]
  | pair _ _ l r => rw [pack,l,r,pack]

private def unpack (w n : Nat) (bs : @& ByteArray) : (d : Nat) → Nat → Nat → Table (BitVec w) d
  | 0, i, _ => .one (.ofNat w (Scale.octets bs i n).toNat)
  | d+1, i, len =>
    let half := len / 2
    .pair (unpack w n bs d i half) (unpack w n bs d (i+half) half)

private theorem complete (n : Nat) (t : Table (BitVec w) d) (a b : ByteArray)
    (small : n ≤ 8) (fit : peak t < 2^(8*n)) :
    unpack w n (pack n t a ++ b) d a.size (2^d*n) = t := by
  induction t generalizing a b with
  | one x =>
    rw [peak] at fit
    have lt : x.toNat < 2^64 :=
      fit.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have ok : x.toNat.toUInt64.toNat = x.toNat := Nat.mod_eq_of_lt lt
    rw [pack,unpack,Packed.octets_store n _ _ _ (by rwa [ok]),ok]
    simp
  | @pair d u v l r =>
    rw [peak,max_lt_iff] at fit
    have suffix : pack n v (pack n u a) = pack n u a ++ pack n v .empty := by
      simpa using append n v (pack n u a) .empty
    have half : 2^(d+1)*n/2 = 2^d*n := by
      rw [pow_succ,mul_right_comm,Nat.mul_div_cancel _ (by decide : 0 < 2)]
    rw [pack,unpack,half,← size n u,r _ _ fit.2,suffix,ByteArray.append_assoc,l _ _ fit.1]

structure Block where
  bytes : Nat
  data : ByteArray

def store (n : Nat) (t : Table (BitVec w) d) : Block :=
  ⟨n,pack n t (.emptyWithCapacity (2^d*n))⟩

/-- The zero tree shares both children. A zero strip costs just a
chain of references when decoded. -/
def blank (w : Nat) : (d : Nat) → Table (BitVec w) d
  | 0 => .one 0
  | d+1 =>
    let x := blank w d
    .pair x x

private theorem empty (w d : Nat) (a : ByteArray) (i len : Nat) :
    unpack w 0 a d i len = blank w d := by
  induction d generalizing i len with
  | zero => rfl
  | succ d ih => rw [blank,unpack,ih,ih]

def load (w d : Nat) (b : Block) :=
  if b.bytes = 0 then blank w d else unpack w b.bytes b.data d 0 b.data.size

theorem payload (n : Nat) (t : Table (BitVec w) d) :
    (store n t).data.size = 2^d*n := by
  rw [store,size]
  exact Nat.zero_add _

theorem load_store (n : Nat) (t : Table (BitVec w) d)
    (small : n ≤ 8) (fit : peak t < 2^(8*n)) : load w d (store n t) = t := by
  have decode (b : Block) : load w d b = unpack w b.bytes b.data d 0 b.data.size := by
    unfold load
    split
    · next hz => rw [hz,empty]
    · rfl
  rw [decode,payload]
  simpa [store,show (ByteArray.emptyWithCapacity (2^d*n)).size = 0 from rfl] using complete n t (.emptyWithCapacity (2^d*n)) .empty small fit

end Uxn.ZK.Transparent.Spectrum

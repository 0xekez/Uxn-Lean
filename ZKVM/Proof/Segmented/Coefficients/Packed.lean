import ZKVM.Proof.Universal.Scale.EntropyWord

/-! Coefficient rows are fixed-width bit vectors. The storage for a column
is one byte array, little-endian within words, low subtree before high.
Reading a column recovers its exact tree without a bit-list intermediate. -/

namespace Uxn.ZK.Proof.Segmented.Packed
open Universal
open Uxn.ZK.Proof.Additive (Table)
open private Scale.lane Scale.lane_eq Scale.lanes Scale.lanes_lt Scale.prepend
  Scale.prepend_bit Scale.octets Scale.byte from ZKVM.Proof.Universal.Scale.EntropyWord

private def store : Nat → UInt64 → ByteArray → ByteArray
  | 0, _, bs => bs
  | n+1, x, bs => store n (x >>> 8) (bs.push x.toUInt8)

private theorem store_size (n : Nat) (x : UInt64) (a : ByteArray) :
    (store n x a).size = a.size + n := by
  induction n generalizing x a with
  | zero => rfl
  | succ n ih => rw [store,ih,ByteArray.size_push]; omega

private theorem store_append (n : Nat) (x : UInt64) (a b : ByteArray) :
    store n x (a ++ b) = a ++ store n x b := by
  induction n generalizing x b with
  | zero => rfl
  | succ n ih =>
    have push : (a ++ b).push x.toUInt8 = a ++ b.push x.toUInt8 := by
      apply ByteArray.ext
      simp only [ByteArray.data_push,ByteArray.data_append,Array.push_append]
    rw [store,store,push,ih]

private theorem next (xs ys : ByteArray) (b : UInt8) :
    Scale.byte (xs.push b ++ ys) xs.size = b := by
  have lt : xs.size < (xs.push b ++ ys).size := by
    rw [ByteArray.size_append,ByteArray.size_push]
    omega
  rw [Scale.byte,dif_pos lt,ByteArray.getElem_append_left (by simp [ByteArray.size_push])]
  exact Array.getElem_push_eq (xs := xs.data) (x := b)

private theorem prepend_split (x : UInt64) : Scale.prepend (x >>> 8) x.toUInt8 = x := by
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases lt : i < 64
  · rw [Scale.prepend_bit _ _ _ lt]
    split
    · rename_i small
      rw [UInt64.toNat_toUInt8,Nat.testBit_mod_two_pow,decide_eq_true small,Bool.true_and]
    · rw [UInt64.toNat_shiftRight,Nat.testBit_shiftRight]
      change x.toNat.testBit (8+(i-8)) = _
      congr 1
      omega
  · have low (u : UInt64) : u.toNat.testBit i = false :=
      Nat.testBit_lt_two_pow (u.toNat_lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [low,low]

private theorem octets_store (n : Nat) (x : UInt64) (a b : ByteArray) (lt : x.toNat < 2^(8*n)) :
    Scale.octets (store n x a ++ b) a.size n = x := by
  induction n generalizing x a with
  | zero =>
    simp only [Nat.mul_zero,pow_zero] at lt
    apply UInt64.toNat_inj.mp
    change 0 = x.toNat
    omega
  | succ n ih =>
    have fit : (x >>> 8).toNat < 2^(8*n) := by
      rw [UInt64.toNat_shiftRight]
      change x.toNat >>> 8 < _
      rw [Nat.shiftRight_eq_div_pow,Nat.div_lt_iff_lt_mul (by decide)]
      rwa [Nat.mul_succ,pow_add] at lt
    have suffix : store n (x >>> 8) (a.push x.toUInt8) =
        a.push x.toUInt8 ++ store n (x >>> 8) .empty := by
      simpa using store_append n (x >>> 8) (a.push x.toUInt8) .empty
    rw [store,Scale.octets,← ByteArray.size_push (b := x.toUInt8),ih _ _ fit,
      suffix,ByteArray.append_assoc,next,prepend_split]

@[inline] private def put64 (x : UInt64) (a : ByteArray) : ByteArray :=
  let x1 := x >>> 8
  let x2 := x1 >>> 8
  let x3 := x2 >>> 8
  let x4 := x3 >>> 8
  let x5 := x4 >>> 8
  let x6 := x5 >>> 8
  (((((((a.push x.toUInt8).push x1.toUInt8).push x2.toUInt8).push x3.toUInt8).push
    x4.toUInt8).push x5.toUInt8).push x6.toUInt8).push (x6 >>> 8).toUInt8

private theorem put64_eq (x : UInt64) (a : ByteArray) : put64 x a = store 8 x a := rfl

private theorem lane_put64 (x : UInt64) (a b : ByteArray) :
    Scale.lane (put64 x a ++ b) a.size = x := by
  rw [Scale.lane_eq,put64_eq]
  exact octets_store 8 x a b x.toNat_lt

private def write : Nat → Nat → ByteArray → ByteArray
  | 0, _, a => a
  | n+1, x, a => write n (x >>> 64) (put64 x.toUInt64 a)

private theorem write_size (n x : Nat) (a : ByteArray) :
    (write n x a).size = a.size + 8*n := by
  induction n generalizing x a with
  | zero => simp [write]
  | succ n ih => rw [write,ih,put64_eq,store_size]; omega

private theorem write_append (n x : Nat) (a b : ByteArray) :
    write n x (a ++ b) = a ++ write n x b := by
  induction n generalizing x b with
  | zero => rfl
  | succ n ih => rw [write,write,put64_eq,put64_eq,store_append,ih]

private theorem join_split (x : Nat) : (x >>> 64 <<< 64) ||| x.toUInt64.toNat = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  change ((x >>> 64 <<< 64) ||| x % 2^64).testBit i = _
  rw [Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,Nat.testBit_mod_two_pow]
  by_cases s : i < 64
  · simp [s,show ¬i ≥ 64 by omega]
  · rw [decide_eq_true (show i ≥ 64 by omega),decide_eq_false s,
      show 64+(i-64) = i by omega]
    simp

private theorem lanes_write (n x : Nat) (a b : ByteArray) (lt : x < 2^(64*n)) :
    Scale.lanes (write n x a ++ b) a.size n = x := by
  induction n generalizing x a with
  | zero =>
    simp only [Nat.mul_zero,pow_zero] at lt
    change 0 = x
    omega
  | succ n ih =>
    have fit : x >>> 64 < 2^(64*n) := by
      rw [Nat.shiftRight_eq_div_pow,Nat.div_lt_iff_lt_mul (by decide)]
      rwa [Nat.mul_succ,pow_add] at lt
    have suffix : write n (x >>> 64) (put64 x.toUInt64 a) =
        put64 x.toUInt64 a ++ write n (x >>> 64) .empty := by
      simpa using write_append n (x >>> 64) (put64 x.toUInt64 a) .empty
    have size : (put64 x.toUInt64 a).size = a.size + 8 := by rw [put64_eq,store_size]
    rw [write,Scale.lanes,← size,ih _ _ fit,suffix,ByteArray.append_assoc,lane_put64,join_split]

variable {w d : Nat}

@[inline] private def read (w n : Nat) (bs : @& ByteArray) (i : Nat) : BitVec w :=
  if full : 64*n = w then
    if one : 1 = n then
      (one ▸ full : 64*1 = w) ▸ (Scale.lane bs i).toBitVec
    else
      BitVec.ofNatLT (Scale.lanes bs i n) (full ▸ Scale.lanes_lt ..)
  else BitVec.ofNat w (Scale.lanes bs i n)

private theorem read_write (n : Nat) (x : BitVec w) (a b : ByteArray) (lt : w ≤ 64*n) :
    read w n (write n x.toNat a ++ b) a.size = x := by
  have fit := x.isLt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) lt)
  apply BitVec.toNat_inj.mp
  unfold read
  split
  · split
    · rename_i _ one
      subst n
      subst w
      change (Scale.lane (put64 x.toNat.toUInt64 a ++ b) a.size).toNat = x.toNat
      rw [lane_put64]
      exact Nat.mod_eq_of_lt x.isLt
    · rw [BitVec.toNat_ofNatLT,lanes_write n _ _ _ fit]
  · rw [BitVec.toNat_ofNat,lanes_write n _ _ _ fit,Nat.mod_eq_of_lt x.isLt]

private def flatten (n : Nat) : {d : Nat} → Table (BitVec w) d → ByteArray → ByteArray
  | _, .one x, a => write n x.toNat a
  | _, .pair u v, a => flatten n v (flatten n u a)

private theorem flatten_size (n : Nat) (t : Table (BitVec w) d) (a : ByteArray) :
    (flatten n t a).size = a.size + 2^d*(8*n) := by
  induction t generalizing a with
  | one => simp [flatten,write_size]
  | pair _ _ l r => rw [flatten,r,l,pow_succ]; ring

private theorem flatten_append (n : Nat) (t : Table (BitVec w) d) (a b : ByteArray) :
    flatten n t (a ++ b) = a ++ flatten n t b := by
  induction t generalizing b with
  | one => rw [flatten,flatten,write_append]
  | pair _ _ l r => rw [flatten,l,r,flatten]

private def expand (w n : Nat) (bs : @& ByteArray) : (d : Nat) → Nat → Nat → Table (BitVec w) d
  | 0, i, _ => .one (read w n bs i)
  | d+1, i, len =>
    let half := len / 2
    .pair (expand w n bs d i half) (expand w n bs d (i+half) half)

private theorem expand_flatten (n : Nat) (t : Table (BitVec w) d) (a b : ByteArray) (lt : w ≤ 64*n) :
    expand w n (flatten n t a ++ b) d a.size (2^d*(8*n)) = t := by
  induction t generalizing a b with
  | one => rw [flatten,expand,read_write _ _ _ _ lt]
  | @pair d u v l r =>
    have suffix : flatten n v (flatten n u a) = flatten n u a ++ flatten n v .empty := by
      simpa using flatten_append n v (flatten n u a) .empty
    have half : 2^(d+1)*(8*n)/2 = 2^d*(8*n) := by
      rw [pow_succ,mul_right_comm, Nat.mul_div_cancel _ (by decide : 0 < 2)]
    rw [flatten,expand,half,← flatten_size n u,r,suffix,ByteArray.append_assoc,l]

def pack (t : Table (BitVec w) d) : ByteArray :=
  let n := (w+63)/64
  flatten n t (.emptyWithCapacity (2^d*(8*n)))

def unpack (w d : Nat) (bs : ByteArray) : Table (BitVec w) d :=
  expand w ((w+63)/64) bs d 0 bs.size

theorem size_pack (t : Table (BitVec w) d) :
    (pack t).size = 2^d*(8*((w+63)/64)) := by
  rw [pack,flatten_size]
  exact Nat.zero_add _

@[simp] theorem unpack_pack (t : Table (BitVec w) d) :
    unpack w d (pack t) = t := by
  rw [unpack,size_pack]
  have ok := expand_flatten ((w+63)/64) t .empty .empty (by omega)
  rw [ByteArray.append_empty,ByteArray.size_empty] at ok
  exact ok

end Uxn.ZK.Proof.Segmented.Packed

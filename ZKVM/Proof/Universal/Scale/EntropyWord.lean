import ZKVM.Proof.Universal.Direct

/-! Compact little-endian bit tape and aligned draws. A complete
64-bit lane performs one bound check and eight byte loads. A partial
last lane has exactly the zero extension of the bit tape. -/
namespace Uxn.ZK.Proof.Universal.Scale
open Geometry
open private draw from ZKVM.Proof.Universal.Random

@[inline] private def byte (bs : @& ByteArray) (i : Nat) : UInt8 :=
  if h : i < bs.size then bs[i] else 0

@[noinline] def tape (bs : @& ByteArray) (i : Nat) : Bool :=
  (byte bs (i / 8)).toNat.testBit (i % 8)

private def fastTape (bs : @& ByteArray) (i : Nat) : Bool :=
  1 &&& (byte bs (i / 8) >>> i.toUInt8) != 0

@[csimp] private theorem tape_fast : tape = fastTape := by
  funext bs i
  have low : i.toUInt8.toNat % 8 = i % 8 := by
    change i % 256 % 8 = i % 8
    exact Nat.mod_mod_of_dvd i (by decide)
  apply Bool.eq_iff_iff.mpr
  simp only [tape,Nat.testBit,fastTape,bne_iff_ne,Ne]
  rw [← UInt8.toNat_inj,UInt8.toNat_and,UInt8.toNat_shiftRight,low]
  rfl

@[inline] private def prepend (u : UInt64) (b : UInt8) : UInt64 :=
  (u <<< 8) ||| b.toUInt64

private theorem prepend_bit (u : UInt64) (b : UInt8) (j : Nat) (lt : j < 64) :
    (prepend u b).toNat.testBit j =
      if j < 8 then b.toNat.testBit j else u.toNat.testBit (j-8) := by
  rw [prepend,UInt64.toNat_or,Nat.testBit_or,UInt8.toNat_toUInt64,UInt64.toNat_shiftLeft,
    Nat.testBit_mod_two_pow,decide_eq_true lt,Bool.true_and,Nat.testBit_shiftLeft]
  change (decide (j ≥ 8) && u.toNat.testBit (j-8) || b.toNat.testBit j) = _
  split
  · simp [show ¬j ≥ 8 by omega]
  · have small := b.toNat_lt.trans_le (Nat.pow_le_pow_right (by decide) (show 8 ≤ j by omega))
    simp [show j ≥ 8 by omega,Nat.testBit_lt_two_pow small]

private def octets (bs : @& ByteArray) (i : Nat) : Nat → UInt64
  | 0 => 0
  | n+1 => prepend (octets bs (i+1) n) (byte bs i)

private theorem octets_bit (bs : ByteArray) (i n j : Nat) (lt : j < 8*n) (small : j < 64) :
    (octets bs i n).toNat.testBit j = tape bs (8*i+j) := by
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    rw [octets,prepend_bit _ _ _ small]
    split
    · rename_i h
      rw [tape,Nat.mul_add_div (by decide),Nat.div_eq_of_lt h,Nat.add_zero,
          Nat.mul_add_mod,Nat.mod_eq_of_lt h]
    · rw [ih (i+1) (j-8) (by omega) (by omega)]
      congr 1
      omega

private def lane (bs : @& ByteArray) (i : Nat) : UInt64 :=
  if h : i+8 ≤ bs.size then
    let a := prepend 0 (bs.get (i+7) (by omega))
    let b := prepend a (bs.get (i+6) (by omega))
    let c := prepend b (bs.get (i+5) (by omega))
    let d := prepend c (bs.get (i+4) (by omega))
    let e := prepend d (bs.get (i+3) (by omega))
    let f := prepend e (bs.get (i+2) (by omega))
    let g := prepend f (bs.get (i+1) (by omega))
    prepend g (bs.get i (by omega))
  else octets bs i 8

private theorem lane_eq (bs : ByteArray) (i : Nat) : lane bs i = octets bs i 8 := by
  unfold lane
  split
  · simp only [octets,byte,dif_pos (show i < bs.size by omega),
      dif_pos (show i+1 < bs.size by omega),dif_pos (show i+2 < bs.size by omega),
      dif_pos (show i+3 < bs.size by omega),dif_pos (show i+4 < bs.size by omega),
      dif_pos (show i+5 < bs.size by omega),dif_pos (show i+6 < bs.size by omega),
      dif_pos (show i+7 < bs.size by omega),Nat.add_assoc]
    rfl
  · rfl

private def lanes (bs : @& ByteArray) (i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (lanes bs (i+8) n <<< 64) ||| (lane bs i).toNat

private theorem lanes_bit (bs : ByteArray) (i n j : Nat) (lt : j < 64*n) :
    (lanes bs i n).testBit j = tape bs (8*i+j) := by
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    rw [lanes,Nat.testBit_or,Nat.testBit_shiftLeft]
    by_cases small : j < 64
    · rw [decide_eq_false (show ¬j ≥ 64 by omega),Bool.false_and,Bool.false_or,lane_eq]
      exact octets_bit bs i 8 j small small
    · have low := (lane bs i).toNat_lt.trans_le
        (Nat.pow_le_pow_right (by decide) (show 64 ≤ j by omega))
      rw [decide_eq_true (show j ≥ 64 by omega),Bool.true_and,Nat.testBit_lt_two_pow low,
        Bool.or_false,ih (i+8) (j-64) (by omega)]
      congr 1
      omega

private theorem lanes_lt (bs : ByteArray) (i n : Nat) :
    lanes bs i n < 2^(64*n) := by
  induction n generalizing i with
  | zero => simp [lanes]
  | succ n ih =>
    rw [lanes,Nat.mul_succ]
    apply Nat.or_lt_two_pow (n := 64*n+64)
    · rw [Nat.shiftLeft_eq,pow_add]
      exact Nat.mul_lt_mul_of_pos_right (ih _) (by positivity)
    · exact (lane bs i).toNat_lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

@[noinline] def scalar (c h : Nat) (bs : @& ByteArray) (x : Nat) : Scalar c h :=
  let w := (FieldAt c h).width
  if aligned : w % 64 = 0 then
    let n := w / 64
    BitVec.ofNatLT (lanes bs (x*(8*n)) n) (by
      have size : 64*n = w := by unfold n; omega
      change lanes bs (x*(8*n)) n < 2^w
      rw [← size]
      exact lanes_lt ..)
  else Circuit.wordDraw c h (tape bs) (x*w)

theorem scalar_eq (c h : Nat) (bs : ByteArray) (x : Nat) :
    scalar c h bs x = Circuit.wordDraw c h (tape bs) (x*(FieldAt c h).width) := by
  unfold scalar
  dsimp only
  by_cases ok : (FieldAt c h).width % 64 = 0
  · erw [dif_pos ok]
    let w := (FieldAt c h).width
    let n := w/64
    have size : 64*n = w := by unfold n; omega
    rw [Circuit.wordDraw_eq]
    apply (FieldAt c h).encode.symm.injective
    rw [draw,Equiv.symm_apply_apply]
    funext j
    have lt : j.val < w := j.isLt
    change (lanes bs (x*(8*n)) n).testBit j.val = _
    rw [lanes_bit _ _ _ _ (by omega)]
    rw [show 8*(x*(8*n)) = x*w by rw [← size]; ring]
  · erw [dif_neg ok]

end Uxn.ZK.Proof.Universal.Scale

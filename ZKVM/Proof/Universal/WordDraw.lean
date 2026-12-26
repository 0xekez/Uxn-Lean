import ZKVM.Proof.Universal.Random

/-! For a 64-bit mask draw, scan the same tape interval from high to
low and shift each bit directly into the destination word. The tape
address remains an unbounded natural. -/
namespace Uxn.ZK.Proof.Universal.Circuit
open Geometry
open private draw from ZKVM.Proof.Universal.Random

namespace Mask

@[inline] private def push (w : UInt64) (b : Bool) : UInt64 :=
  (w <<< 1) ||| (if b then 1 else 0)

private theorem push_bit (w : UInt64) (b : Bool) (j : Nat) (lt : j < 64) :
    (push w b).toNat.testBit j =
      if j = 0 then b else w.toNat.testBit (j-1) := by
  have low : Nat.testBit 1 j = decide (0 = j) := Nat.testBit_two_pow (n := 0)
  have shift : (w <<< 1).toNat.testBit j =
      (decide (j ≥ 1) && w.toNat.testBit (j-1)) := by
    rw [UInt64.toNat_shiftLeft,Nat.testBit_mod_two_pow,decide_eq_true lt,Bool.true_and]
    exact Nat.testBit_shiftLeft _
  rw [push,UInt64.toNat_or,Nat.testBit_or,shift]
  cases b <;> cases j <;> simp [low]

private def scan (r : @& Coins) (start : Nat) : Nat → UInt64 → UInt64
  | 0, w => w
  | n+1, w => scan r start n (push w (r (start+n)))

private theorem scan_bit (r : Coins) (start n : Nat) (w : UInt64) (i : Nat) (lt : i < 64) :
    (scan r start n w).toNat.testBit i =
      if i < n then r (start+i) else w.toNat.testBit (i-n) := by
  induction n generalizing w with
  | zero => simp [scan]
  | succ n ih =>
    rw [scan,ih]
    by_cases h : i < n
    · rw [if_pos h,if_pos (by omega)]
    rw [if_neg h,push_bit _ _ _ (by omega)]
    by_cases eq : i = n
    · subst i
      simp
    rw [if_neg (by omega),if_neg (by omega),Nat.sub_sub]

private def packed (r : Coins) (start : Nat) : BitVec 64 :=
  (scan r start 64 0).toBitVec

end Mask

@[noinline] def wordDraw (c h : Nat) (r : Coins) (start : Nat) : Scalar c h :=
  if eq : (FieldAt c h).width = 64 then (Mask.packed r start).cast eq.symm
  else draw (FieldAt c h) r start

theorem wordDraw_eq (c h : Nat) (r : Coins) (start : Nat) :
    wordDraw c h r start = draw (FieldAt c h) r start := by
  unfold wordDraw
  by_cases eq : (FieldAt c h).width = 64
  · erw [dif_pos eq]
    apply (FieldAt c h).encode.symm.injective
    rw [draw,Equiv.symm_apply_apply]
    funext i
    change ((Mask.packed r start).cast eq.symm).getLsbD i.val = r (start+i.val)
    rw [BitVec.getLsbD_cast]
    have lt : i.val < 64 := i.isLt.trans_le eq.le
    change (Mask.scan r start 64 0).toNat.testBit i.val = _
    rw [Mask.scan_bit _ _ _ _ _ lt,if_pos lt]
  · erw [dif_neg eq]

end Uxn.ZK.Proof.Universal.Circuit

import ZKVM.Proof.Universal.Cpu.Alu

namespace Uxn.ZK.Proof.Universal.Cpu.Alu
open Air Proximity

private theorem flag_zero (f : Binary) : flag (0:f.K) = bits f.K 0#16 := by
  funext i
  simp [bits,flag,liftBit]

private theorem flag_one (f : Binary) : flag (1:f.K) = bits f.K 1#16 := by
  funext i
  simp [bits,flag,liftBit]

private theorem flag_eq (f : Binary) (a b : Word) :
    ZeroTest.honest f.K (a ^^^ b) 15 = if a = b then 1 else 0 := by
  have h := ZeroTest.result (n := 15) (a ^^^ b) _
    ((ZeroTest.correct (R := f.K) _ _).mpr rfl)
  simpa [liftBit,BitVec.xor_eq_zero_iff,show Fin.last 15 = (15 : Fin 16) from rfl] using h

private theorem flag_ge (f : Binary) (a b : Word) :
    Add.honest f b (~~~a) true 15 = if b < a then 0 else 1 := by
  have h : b.ult a = !BitVec.carry 16 b (~~~a) true := BitVec.ult_eq_not_carry b a
  simp only [← BitVec.ult_iff_lt,h]
  change liftBit (R := f.K) (BitVec.carry 16 b (~~~a) true) = _
  cases BitVec.carry 16 b (~~~a) true <;> rfl

private theorem sft (a b : Word) :
    (b >>> (a.setWidth 4).toNat) <<< (nibble a).toNat = Kind.apply a b .sft := by
  let s := a.setWidth 8
  have low : (a.setWidth 4).toNat = (s &&& 0x0f).toNat := by
    rw [BitVec.toNat_and,show (0x0f : Byte).toNat = 2^4-1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod,← BitVec.toNat_setWidth]
    exact congrArg BitVec.toNat (BitVec.setWidth_setWidth_of_le a (by decide)).symm
  have high : (nibble a).toNat = (s >>> 4).toNat := by
    simp only [nibble,s,BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    omega
  rw [low,high]
  rfl

theorem result_honest (f : Binary) (k : Kind) (a b : Word) :
    result (bits f.K a) (bits f.K b) (honest f k.divide a b) k = bits f.K (k.apply a b) := by
  cases k with
  | inc | add => exact Add.sum f _ _ _ ((Add.correct f _ _ false _).mpr rfl)
  | sub =>
    apply Add.difference
    rw [← bits_not]
    exact (Add.correct f _ _ true _).mpr rfl
  | mul => exact funext (Air.Mul.low f a b _ ((Air.Mul.correct f _ _ _).mpr rfl))
  | div | and => rfl
  | ora =>
    simp only [result,honest,Kind.apply,bits_or f,bits_and f]
  | eor => exact (bits_xor f _ _).symm
  | sft =>
    rw [← sft]
    rfl
  | equ | neq =>
    simp only [result,honest,Kind.apply,flag_eq]
    by_cases h : a = b <;> simp [h,flag_zero,flag_one]
  | gth =>
    simp only [result,honest,Kind.apply,flag_eq,flag_ge]
    simp only [BitVec.lt_def,← BitVec.toNat_inj]
    rcases Nat.lt_trichotomy a.toNat b.toNat with h|h|h
    · simp [h,ne_of_lt h,not_lt.mpr (le_of_lt h),flag_one]
    · simp [h,flag_zero]
    · simp [h,ne_of_gt h,not_lt.mpr (le_of_lt h),flag_zero]
  | lth =>
    simp only [result,honest,Kind.apply,flag_ge,gt_iff_lt]
    split <;> simp [flag_zero,flag_one]

theorem extract (f : Binary) (k : Kind) (a b : Word) (w : Columns f.K)
    (h : Vanish (residuals (liftBit k.divide) (bits f.K a) (bits f.K b) w)) :
    result (bits f.K a) (bits f.K b) w k = bits f.K (k.apply a b) := by
  rw [(correct f _ _ _ _).mp h,result_honest]

/-- Ordinary ALU instructions compiled to the same operand order used
by the adder, divider and barrel shifter. -/
def operation (k : Kind) (m : Mode) (r : Regs) : Code :=
  let s := beginStack r m
  let put (t : Source) (a b : Word) :=
    let x := k.apply a b
    if k.test then push8 m.ret t.r (x.setWidth 8) finish else push m.ret m.short t.r x finish
  match k with
  | .inc => pop m s fun a t => put t a 0
  | .sft => pop8 m s fun a t => pop m t fun b u => put u (a.setWidth 16) b
  | _ => pop m s fun a t => pop m t fun b u => put u a b

theorem operation_eq (k : Kind) (m : Mode) (r : Regs) :
    operation k m r = normal r k.op m := by
  cases k <;> try rfl
  all_goals
    simp only [operation,Kind.op,Kind.apply,Kind.test,if_true,if_false,Bool.false_eq_true,normal,
      BitVec.setWidth_setWidth_of_le _ (show 8 ≤ 16 by decide),BitVec.setWidth_eq]
  all_goals
    congr 1
    funext a t
    congr 1
    funext b u
    split <;> rfl

end Uxn.ZK.Proof.Universal.Cpu.Alu

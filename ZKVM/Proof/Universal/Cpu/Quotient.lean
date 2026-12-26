import ZKVM.Proof.Universal.Cpu.Mul
import ZKVM.Proof.Universal.Cpu.Word

/-! Division is checked through the same full-width multiplier as MUL.
For n-bit inputs the product plus the remainder fits in 2n bits.
The divisor-zero case forces quotient zero and the original dividend
as remainder, exactly as in Lean's BitVec. -/
namespace Uxn.ZK.Proof.Universal.Cpu.Air.Quotient
open Air.Mul
variable {n : Nat}

theorem no_wrap (a q r : BitVec n) :
    (wide a * wide q + wide r).toNat = a.toNat * q.toNat + r.toNat := by
  have big : a.toNat * q.toNat + r.toNat < 2^(n+n) := by
    rw [Nat.pow_add]
    have h := Nat.mul_le_mul_right q.toNat (Nat.le_of_lt a.isLt)
    have h' := Nat.mul_le_mul_left (2^n) (show q.toNat + 1 ≤ 2^n from q.isLt)
    rw [Nat.mul_add,Nat.mul_one] at h'
    have := r.isLt
    omega
  simp only [BitVec.toNat_add,BitVec.toNat_mul,wide,
    BitVec.toNat_setWidth_of_le (Nat.le_add_right n n)]
  rw [Nat.mod_eq_of_lt (show a.toNat * q.toNat < 2^(n+n) by omega),Nat.mod_eq_of_lt big]

theorem unique (a b q r : BitVec n) :
    wide a * wide q + wide r = wide b ∧ (a = 0 → q = 0) ∧ (a ≠ 0 → r < a) ↔
    q = b / a ∧ r = b % a := by
  have eq : wide a * wide q + wide r = wide b ↔ r.toNat + a.toNat * q.toNat = b.toNat := by
    rw [← BitVec.toNat_inj,no_wrap,Nat.add_comm]
    rw [wide,BitVec.toNat_setWidth_of_le (Nat.le_add_right n n)]
  rw [eq]
  by_cases z : a = 0
  · subst a
    simp [← BitVec.toNat_inj,and_comm]
  · have pos : 0 < a.toNat := by
      have nz : a.toNat ≠ 0 := by intro e; exact z (BitVec.eq_of_toNat_eq e)
      omega
    rw [← BitVec.toNat_inj (x := q) (y := b/a),← BitVec.toNat_inj (x := r),BitVec.toNat_udiv,
      BitVec.toNat_umod,eq_comm (a := q.toNat),eq_comm (a := r.toNat),Nat.div_mod_unique pos]
    change a ≠ 0#n at z
    simp [z,BitVec.lt_def]

end Uxn.ZK.Proof.Universal.Cpu.Air.Quotient

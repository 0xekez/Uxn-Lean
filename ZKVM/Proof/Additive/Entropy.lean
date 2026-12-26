import ZKVM.Proof.Additive.Store

/-! Injective indices for fixed-width bit vectors and strided coin blocks. -/
namespace Uxn.ZK.Proof.Additive.Entropy
open Proximity

variable {d : Nat}

def number : {d : Nat} → VectorBits d → Nat
  | 0, _ => 0
  | _+1, i => 2*number (Fin.tail (α := fun _ => Bool) i) + (i 0).toNat

theorem number_lt (i : VectorBits d) : number i < 2^d := by
  induction d with
  | zero => rw [number,pow_zero]; decide
  | succ d ih =>
    have := ih (Fin.tail (α := fun _ => Bool) i)
    rw [number,Nat.pow_succ']
    cases i 0 <;> simp [Bool.toNat] <;> omega

theorem number_injective : Function.Injective (@number d) := by
  intro i j eq
  induction d with
  | zero => exact Subsingleton.elim _ _
  | succ d ih =>
    rw [number,number] at eq
    have same : i 0 = j 0 := by
      cases a : i 0 <;> cases b : j 0 <;> simp [a,b,Bool.toNat] at eq ⊢ <;> omega
    have tail := ih (i := Fin.tail (α := fun _ => Bool) i)
      (j := Fin.tail (α := fun _ => Bool) j) (by rw [same] at eq; omega)
    funext p
    cases p using Fin.cases with
    | zero => exact same
    | succ r => exact congrFun tail r

def digit (base stride : Nat) (i : Fin stride) := base*stride + i.val

theorem digit_lt {a m q : Nat} (lt : a < m) (i : Fin q) : digit a q i < m*q := by
  have h := Nat.mul_le_mul_right q lt
  rw [Nat.succ_mul] at h
  unfold digit
  omega

theorem digit_inj {a c q : Nat} {i j : Fin q} (eq : digit a q i = digit c q j) :
    a = c ∧ i = j := by
  have same : a = c := by
    rcases lt_trichotomy a c with low|same|high
    · have := digit_lt low i
      unfold digit at *
      omega
    · exact same
    · have := digit_lt high j
      unfold digit at *
      omega
  subst c
  exact ⟨rfl,Fin.ext (Nat.add_left_cancel eq)⟩

end Uxn.ZK.Proof.Additive.Entropy

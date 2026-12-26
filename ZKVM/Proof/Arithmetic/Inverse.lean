import ZKVM.Proof.Arithmetic.Tower
import Mathlib.GroupTheory.OrderOfElement

/-!
The recurrence for x^(2^j−1) uses one square and one multiplication
per bit of field width. The last step also gives the specified
zero inverse for x = 0, including in the two-element field.
-/
namespace Uxn.ZK.Proof.Arithmetic
open Proximity Compute

section
variable {K : Type} [Field K]

private def ones (x : K) (j : Nat) := x^(2^j-1)

private theorem shift (x : K) (j : Nat) :
    ones x (j+1) = ones x j * ones x j * x := by
  unfold ones
  rw [← pow_add,← pow_succ]
  have pos := Nat.two_pow_pos j
  congr 1
  rw [Nat.pow_succ]
  omega

private theorem nonzero [Fintype K] [DecidableEq K] (x : K) (h : x ≠ 0) :
    x^(Fintype.card K - 1) = 1 := by
  have order := pow_card_eq_one (x := Units.mk0 x h)
  rw [Fintype.card_units] at order
  exact (Units.val_pow_eq_pow_val _ _).symm.trans (congrArg Units.val order)

end

private theorem inverse (f : Binary) (x : f.K) :
    let y := ones x (f.width-1)
    x⁻¹ = y*y*(y*y*x) := by
  intro y
  by_cases h : x = 0
  · simp [h]
  have big : 1 < 2^f.width := f.card ▸ Fintype.one_lt_card
  have width : f.width-1+1 = f.width := by
    by_cases z : f.width = 0
    · simp [z] at big
    · omega
  have eq : y*y*x = 1 := by
    rw [show y = ones x (f.width-1) from rfl,← shift,width,ones,← f.card]
    exact nonzero x h
  rw [eq,mul_one]
  exact inv_eq_of_mul_eq_one_left eq

namespace Ready
variable {I : Type} {e : Env I} {f : I → Binary} {x y : (i : I) → (f i).K}

theorem inv (r : Ready e f) (a : Value e f x) : Value e f (fun i => (x i)⁻¹) := by
  let state := fun i t => (f i).write (ones (x i) t)
  have start : Computes e (fun i => state i 0) := by
    simp only [state,ones,pow_zero,Nat.sub_self]
    exact r.one
  have last : Value e f (fun i => ones (x i) ((f i).width-1)) := by
    refine r.width.pred.iterate state start
      ⟨_,r.width.bound,fun i _ _ => ((f i).write_length _).le⟩ ?_
    intro J d b t access _ _ acc
    have h := r.pull access
    have z : Value d (fun j => f (b j)) (fun j => ones (x (b j)) (t j)) := acc
    exact (h.mul (h.mul z z) (a.pull access)).eq fun _ => (shift _ _).symm
  have sq := r.mul last last
  exact (r.mul sq (r.mul sq a)).eq fun i => (inverse (f i) (x i)).symm

theorem div (r : Ready e f) (a : Value e f x) (b : Value e f y) :
    Value e f (fun i => x i / y i) :=
  (r.mul a (r.inv b)).eq fun _ => (div_eq_mul_inv _ _).symm

end Ready
end Uxn.ZK.Proof.Arithmetic

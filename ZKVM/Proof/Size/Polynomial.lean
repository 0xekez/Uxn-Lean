import Mathlib.Algebra.Order.Ring.Nat
import ZKVM.Proof.Logic.Size

/-! Polynomial bounds uniform in the program, arguments and output.
Only the security parameter and logSteps enter the base. -/
namespace Uxn.ZK.Proof.Size
open Logic.Processor

abbrev Quantity := Nat → PublicInput → PublicOutput → Nat

def Poly (f : Quantity) := ∃ d : Nat, ∀ n x y, f n x y ≤ size n x ^ d

namespace Poly
variable {f g : Quantity}

theorem two (n : Nat) (x : PublicInput) : 2 ≤ size n x := Nat.le_add_left _ _

theorem mono (h : Poly f) (le : ∀ n x y, g n x y ≤ f n x y) : Poly g := by
  obtain ⟨d,h⟩ := h
  exact ⟨d,fun n x y => (le n x y).trans (h n x y)⟩

theorem const (a : Nat) : Poly (fun _ _ _ => a) :=
  ⟨a,fun n x _ => (Nat.lt_two_pow_self (n := a)).le.trans (Nat.pow_le_pow_left (two n x) a)⟩

theorem base : Poly (fun n x _ => size n x) := ⟨1,by simp⟩

theorem security : Poly (fun n _ _ => n) := base.mono (by intros; unfold size; omega)

theorem mul (p : Poly f) (q : Poly g) : Poly (fun n x y => f n x y * g n x y) := by
  obtain ⟨d,h⟩ := p
  obtain ⟨e,k⟩ := q
  exact ⟨d+e,fun n x y => by rw [pow_add]; exact Nat.mul_le_mul (h ..) (k ..)⟩

theorem add (p : Poly f) (q : Poly g) : Poly (fun n x y => f n x y + g n x y) := by
  obtain ⟨d,h⟩ := p
  obtain ⟨e,k⟩ := q
  refine ⟨max d e + 1,fun n x y => ?_⟩
  have pos : 0 < size n x := Nat.lt_of_lt_of_le (by decide) (two n x)
  rw [Nat.pow_succ']
  refine le_trans ?_ (Nat.mul_le_mul_right _ (two n x))
  rw [two_mul]
  exact Nat.add_le_add ((h n x y).trans (Nat.pow_le_pow_right pos (le_max_left _ _)))
    ((k n x y).trans (Nat.pow_le_pow_right pos (le_max_right _ _)))

theorem sub (p : Poly f) (g : Quantity) : Poly (fun n x y => f n x y - g n x y) :=
  p.mono (fun _ _ _ => Nat.sub_le ..)

theorem sup (p : Poly f) (q : Poly g) : Poly (fun n x y => max (f n x y) (g n x y)) :=
  (p.add q).mono (fun _ _ _ => max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))

end Poly
end Uxn.ZK.Proof.Size

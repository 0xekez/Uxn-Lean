import ZKVM.Proof.Size.Polynomial
import ZKVM.Proof.Universal.Indexed
import ZKVM.Proof.Universal.Boot
import ZKVM.Proof.Universal.AdjacentAir.Core

/-! Size the prover grid for the ROM, the declared number of ticks and
all openings of the masked columns. Its logarithm is polynomial in the
security parameter and logSteps, independently of public data lengths.
The grid itself is linear in the step bound plus a masking allowance. -/
namespace Uxn.ZK.Proof.Universal.Parameters
open Geometry Proximity Size

def bits (n : Nat) := (n-1).log2+1

theorem fits (n : Nat) : n ≤ 2^bits n := by
  have := Nat.lt_log2_self (n := n-1)
  unfold bits
  omega

theorem least (n k : Nat) (positive : 0 < k) (enough : n ≤ 2^k) : bits n ≤ k := by
  unfold bits
  by_cases zero : n-1 = 0
  · rw [zero]; exact positive
  exact (Nat.log2_lt zero).mpr (by omega)

theorem bits_le (n : Nat) : bits n ≤ n+1 := by
  have := Nat.log2_le_self (n-1)
  unfold bits
  omega

private theorem adjust (j : Nat) : bits (2*j+4) ≤ j+2 := by
  apply least _ _ (by omega)
  induction j with
  | zero => decide
  | succ j ih =>
    rw [Nat.pow_succ 2 (j+2)]
    omega

def maskBound (n : Nat) :=
  let j := bits (4*n)
  j + bits (2*j+4)

/-- Size the grid from the actual number of openings allowed at the
upper bound. Shrinking the grid can only reduce that opening count. -/
def masking (n : Nat) := bits (4*n*(maskBound n+2))

def clock (x : PublicInput) := min (bootClockBits x) (max 16 (x.logSteps+4)+1)
def height (n : Nat) (x : PublicInput) := max (clock x) (masking n)

theorem boot (n : Nat) {x : PublicInput} (ok : x.rom.size ≤ 0xff00) :
    bootClockBits x ≤ height n x :=
  le_max_of_le_left (le_min le_rfl (boot_clock_cap x ok))

private theorem bound_room (n : Nat) : 4*n*(maskBound n+2) ≤ 2^maskBound n := by
  unfold maskBound
  dsimp only
  rw [pow_add]
  refine Nat.mul_le_mul (fits _) (le_trans ?_ (fits _))
  have := adjust (bits (4*n))
  omega

theorem masking_le (n : Nat) : masking n ≤ maskBound n :=
  least _ _ (by dsimp only [maskBound,bits]; omega) (bound_room n)

private theorem initial (n : Nat) : 4*n*(masking n+2) ≤ 2^masking n :=
  (Nat.mul_le_mul_left (4*n) (Nat.add_le_add_right (masking_le n) 2)).trans (fits _)

theorem room (n : Nat) {h : Nat} (le : masking n ≤ h) : 4*n*(h+2) ≤ 2^h := by
  induction h, le using Nat.le_induction with
  | base => exact initial n
  | succ h _ ih =>
    rw [Nat.pow_succ]
    have := Nat.mul_le_mul_left (4*n) (show h+1+2 ≤ h+2+(h+2) by omega)
    exact this.trans (by rw [Nat.mul_add]; omega)

theorem polynomial : Poly (fun n x _ => height n x) := by
  apply ((Poly.const 16).add ((Poly.const 8).mul Poly.base)).mono
  intro n x _
  have := adjust (bits (4*n))
  have := bits_le (4*n)
  have limit := masking_le n
  dsimp only [maskBound] at limit
  dsimp only [height,clock,Logic.Processor.size]
  omega

theorem round_bound (n : Nat) : 2^bits n ≤ 2*(n+1) := by
  rw [bits,Nat.pow_succ']
  apply Nat.mul_le_mul_left
  by_cases h : n-1 = 0
  · simp [h]
  exact (Nat.log2_self_le h).trans (by omega)

/-- A common grid can accommodate two row bounds by taking the larger depth. -/
theorem rows_max {i j a b : Nat} (left : 2^i ≤ a) (right : 2^j ≤ b) :
    2^max i j ≤ a+b := by
  rcases le_total i j with h|h
  · rw [max_eq_right h]
    exact right.trans (Nat.le_add_left ..)
  · rw [max_eq_left h]
    exact left.trans (Nat.le_add_right ..)

/-- Execution needs linearly many rows in the deadline. The additional
rows for masking depend only on the security parameter. -/
theorem rows (n : Nat) (x : PublicInput) :
    2^height n x ≤ 2*(65536+16*x.steps) + 2*(4*n+1)*(2*(2*(4*n+1)+5)) := by
  have c : 2^clock x ≤ 2*(65536+16*x.steps) := by
    refine (Nat.pow_le_pow_right (by decide : 0 < 2) (min_le_right ..)).trans ?_
    rw [Nat.pow_succ']
    apply Nat.mul_le_mul_left
    rcases le_total 16 (x.logSteps+4) with h|h
    · rw [max_eq_right h,pow_add,PublicInput.steps]
      omega
    · rw [max_eq_left h]
      omega
  have m : 2^masking n ≤ 2*(4*n+1)*(2*(2*(4*n+1)+5)) := by
    apply le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (masking_le n))
    dsimp only [maskBound]
    rw [pow_add]
    apply Nat.mul_le_mul (round_bound _)
    apply (round_bound _).trans
    have := bits_le (4*n)
    omega
  exact rows_max c m

/-- One field supports FRI, injective memory packets, the column mixing
bound and the largest gate family. The tower rounds up to powers of two. -/
def need (n h k d : Nat) := max (3*n) (max (33+h)
  (n + max (bits (k+(h+1)*2) + (h+5)) (bits d)))

def capacity (n h k d : Nat) := (need n h k d + 1)/3

variable {n c h k d : Nat}

theorem capacity_poly {H K D : Quantity} (ph : Poly H) (pk : Poly K) (pd : Poly D) :
    Poly (fun n x y => capacity n (H n x y) (K n x y) (D n x y)) := by
  apply ((((Poly.const 40).add ((Poly.const 3).mul Poly.security)).add
    ((Poly.const 3).mul ph)).add (pk.add pd)).mono
  intro n x y
  have := bits_le (K n x y+(H n x y+1)*2)
  have := bits_le (D n x y)
  dsimp only [capacity,need]
  omega

theorem packets (ok : need n h k d ≤ (FieldAt c h).width) : 33+h ≤ (FieldAt c h).width := by
  unfold need at ok
  omega

theorem mixing (ok : need n h k d ≤ (FieldAt c h).width) :
    MixFits n c h k (h+1) := by
  unfold need at ok
  constructor
  · apply le_trans _ (Nat.le_mul_of_pos_right _ (by omega))
    omega
  · have bound : Fintype.card (Point h)+1 ≤ 2^(h+5) := by
      rw [positions, Nat.pow_add 2 h 5,Nat.pow_succ]
      have := Nat.two_pow_pos h
      omega
    refine (Nat.mul_le_mul_right (2^n) (Nat.mul_le_mul (fits _) bound)).trans ?_
    rw [← pow_add,← pow_add]
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    omega

end Uxn.ZK.Proof.Universal.Parameters

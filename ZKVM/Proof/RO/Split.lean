import ZKVM.Proof.RO.Coins
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
Finite counting with interleaved random tapes. This relates the
independent-coin result to the exact `Coins.split` used by the forgery
game, including odd tape lengths.
-/
namespace Uxn.ZK.Proof.RO

private def prepend (b : Bool) (r : Coins) : Coins
  | 0 => b
  | i+1 => r i

private theorem split_prepend (b : Bool) (r : Coins) :
    (prepend b r).split = (prepend b r.split.2,r.split.1) := by
  apply Prod.ext
  · funext i
    cases i with
    | zero => rfl
    | succ i => simp [Coins.split,prepend,Nat.mul_succ]
  · rfl

private def total (m : Nat) (f : Coins → Nat) := ∑ i ∈ Finset.range (2^m), f i.testBit

private theorem total_succ (m : Nat) (f : Coins → Nat) :
    total (m+1) f = total m (fun r => f (prepend false r)) + total m (fun r => f (prepend true r)) := by
  have shift (i : Nat) : i.testBit = prepend (i.testBit 0) (i/2).testBit := by
    funext j
    cases j with
    | zero => rfl
    | succ j => exact Nat.testBit_succ i j
  unfold total
  rw [Nat.pow_succ']
  generalize 2^m = n
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Nat.mul_succ,Finset.sum_range_succ,ih]
    rw [shift (2*n),shift (2*n+1),show (2*n).testBit 0 = false by simp [Nat.testBit_zero],
      show (2*n+1).testBit 0 = true by simp [Nat.testBit_zero],
      show 2*n/2 = n by omega,show (2*n+1)/2 = n by omega]
    omega

private theorem total_swap (m n : Nat) (f : Coins → Coins → Nat) :
    total m (fun a => total n (f a)) = total n (fun b => total m (fun a => f a b)) := by
  unfold total
  rw [Finset.sum_comm]

private theorem total_split (m : Nat) (f : Coins → Coins → Nat) :
    total m (fun r => f r.split.1 r.split.2) =
      total (m/2) (fun c => total ((m+1)/2) (fun h => f h c)) := by
  induction m generalizing f with
  | zero =>
    have eq : Coins.split (0 : Nat).testBit = ((0 : Nat).testBit,(0 : Nat).testBit) := by
      apply Prod.ext <;> funext i <;> simp [Coins.split]
    simp [total,eq]
  | succ m ih =>
    rw [total_succ]
    simp only [split_prepend]
    rw [ih (fun a b => f (prepend false b) a),ih (fun a b => f (prepend true b) a),
      total_swap (m/2) ((m+1)/2) (fun b a => f (prepend false b) a),
      total_swap (m/2) ((m+1)/2) (fun b a => f (prepend true b) a),
      show (m+1+1)/2 = m/2+1 by omega]
    simp only [total_succ]
    unfold total
    rw [Finset.sum_add_distrib]

private theorem total_bool (m : Nat) (f : Coins → Bool) :
    total m (fun r => (f r).toNat) = Game.wins m f := by
  unfold total Game.wins
  generalize 2^m = n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,List.range_succ,List.countP_append,ih,List.countP_singleton]
    cases eq : f n.testBit <;> simp [eq]

theorem wins_split (m : Nat) (f : Coins → Coins → Bool) :
    Game.wins m (fun r => f r.split.1 r.split.2) =
      ∑ i ∈ Finset.range (2^(m/2)), Game.wins ((m+1)/2) (fun h => f h i.testBit) := by
  rw [← total_bool,total_split m (fun h c => (f h c).toNat)]
  simp only [total_bool]
  rfl

private theorem grows (d n : Nat) (large : 2^(max d 6) ≤ n) :
    n^d ≤ 2^n := by
  have poly : ∀ k : Nat, 6 ≤ k → (k+1)^2 ≤ 2^k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [Nat.pow_succ 2]; nlinarith
  have positive : n ≠ 0 := (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) large).ne'
  have scale := (Nat.le_log2 positive).mpr large
  have bound : (n.log2+1) * d ≤ n :=
    (Nat.mul_le_mul_left _ (show d ≤ n.log2+1 by omega)).trans (by
      rw [← Nat.pow_two]
      exact (poly _ (by omega)).trans (Nat.log2_self_le positive))
  exact (Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_log2_self) d).trans
    (by rw [← Nat.pow_mul]; exact Nat.pow_le_pow_right (by decide) bound)

end Uxn.ZK.Proof.RO

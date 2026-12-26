import ZKVM.Proof.RO.Risk
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Combine all adaptive queries on the oracle half of the tape, with
an arbitrary independent algorithm on the other half. -/
namespace Uxn.ZK.Proof.RO

abbrev Interaction := Coins → Read Bool

def Interaction.outcome (play : Interaction) (r : Coins) :=
  (play r.split.2 {tape := r.split.1}).1

theorem Interaction.bound {fee Q : Nat} (play : Interaction) (m threshold : Nat)
    (reads : ∀ c, Reads Q (play c)) (risk : Risk Q fee)
    (large : ∀ c r, (play c {tape := r}).1 = true →
      threshold ≤ risk.score (play c {tape := r}).2.table) (room : Q ≤ (m+1)/2) :
    Game.wins m play.outcome * threshold ≤ 2^m * (Q * fee) := by
  unfold outcome
  rw [wins_split m (fun r c => (play c {tape := r}).1),Finset.sum_mul]
  have each (c : Coins) :
      Game.wins ((m+1)/2) (fun r => (play c {tape := r}).1) * threshold ≤
        2^((m+1)/2) * (Q * fee) := by
    have bound := risk.bound (reads c) [] _ threshold (by simp) room (large c)
    rwa [risk.empty,Nat.zero_add] at bound
  refine (Finset.sum_le_sum (fun i _ => each i.testBit)).trans ?_
  rw [Finset.sum_const,Finset.card_range,Nat.nsmul_eq_mul,← Nat.mul_assoc,← Nat.pow_add,
    show m/2 + (m+1)/2 = m by omega]

open private grows from ZKVM.Proof.RO.Split

theorem close_of_exponential {g : Game} (e n₀ : Nat)
    (bound : ∀ n ≥ n₀, ∃ m₀, ∀ m ≥ m₀, Game.wins m (g n) * 2^n ≤ 2^m * n^e) :
    Game.Close g (fun _ _ => false) := by
  intro d
  refine ⟨max n₀ (2^(max (e+d) 6)),fun n large => ?_⟩
  obtain ⟨m₀,ok⟩ := bound n (by omega)
  refine ⟨m₀,fun m room => ?_⟩
  have zero : Game.wins m (fun _ => false) = 0 := by simp [Game.wins]
  simp only [zero,Int.natCast_zero,sub_zero,Int.natAbs_natCast]
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos n)
  rw [Nat.mul_right_comm]
  refine (Nat.mul_le_mul_right _ (ok m room)).trans ?_
  rw [Nat.mul_assoc,← Nat.pow_add]
  exact Nat.mul_le_mul_left _ (grows _ _ (by omega))

end Uxn.ZK.Proof.RO

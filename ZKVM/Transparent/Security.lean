import ZKVM.Transparent.Hybrid

/-! Count adaptive distinguishing successes on the actual interleaved
zero-padded tape. The finite advantage charges the number of turns once.
Both games use the same history budget, including all proof requests. -/
namespace Uxn.ZK.Transparent
open Proof.Oracles
open Proof.Uniform (Gap tally tape)
open Code (bits)
open Finset

noncomputable section

variable (A : Cost.PPT) {n B v q k e m : Nat} {F R I : Party}

private theorem wins (F : Party) (n m : Nat) :
    Game.wins m (game reference A F n) =
    tally (m/2) (fun c => tally ((m+1)/2) (fun r =>
      win (play A (bound A n) (F n) c (bound A n) (bits n)) ⟨r,[]⟩)) := by
  rw [← Proof.Uniform.tally_wins]
  simp only [game,trial,Tree.eval,Tree.run_bind,Tree.run]
  exact Proof.Uniform.split m (fun r c =>
    win (play A (bound A n) (F n) c (bound A n) (bits n)) ⟨r,[]⟩)

private theorem count (law : Law F n (bound A n) v q) (h : room (bound A n) v ≤ m/2) :
    Fintype.card (Rows (bound A n) v) * Game.wins m (game reference A F n) =
      tally (m/2) (fun c => tally ((m+1)/2) (fun r =>
        total A c F n (bound A n) (bound A n) v (bits n) ⟨r,[]⟩)) := by
  rw [wins,count_rows A law h (bits n)
    (fun t => tally ((m+1)/2) fun r => win t ⟨r,[]⟩)]
  apply congrArg (tally _)
  funext c
  exact sum_comm

private theorem reference_bound (realLaw : Law R n (bound A n) v q)
    (simLaw : Law I n (bound A n) v q) (ro : Ordinary R)
    (one : Local R I n (bound A n) v (cost (bound A n) q (bound A n)) k e)
    (h : room (bound A n) v ≤ m/2) (space : cost (bound A n) q (bound A n)+k ≤ (m+1)/2) :
    Gap (3*n) (2^m*(bound A n*e))
      (Game.wins m (game reference A R n)) (Game.wins m (game reference A I n)) := by
  let B := bound A n
  have all := Gap.tally (m := m/2) fun c =>
    hybrid A c realLaw simLaw ro one B (bits n) [] (by simp [B]) _ space
  rw [← count A realLaw h,← count A simLaw h,← Nat.mul_assoc,← Nat.pow_add,
    show m/2 + (m+1)/2 = m by omega,loss,Nat.mul_left_comm (2^m)] at all
  have pos : 0 < Fintype.card (Rows B v) := Fintype.card_pos
  unfold Gap at all ⊢
  simp only [B,Nat.mul_assoc,← Nat.mul_add] at all
  exact ⟨Nat.le_of_mul_le_mul_left all.1 pos,Nat.le_of_mul_le_mul_left all.2 pos⟩

end
end Uxn.ZK.Transparent

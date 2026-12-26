import ZKVM.Proof.RO.Reads
import ZKVM.Proof.RO.Split

/-!
A finite-tape bound for adaptive bit queries. A potential is a function
of the entries the machines have actually read. Each fresh bit may add
at most a fixed amount in expectation. Repeated keys cost nothing.
-/
namespace Uxn.ZK.Proof.RO

private theorem halves (n : Nat) (f : Bool → Coins → Bool) :
    Game.wins (n+1) (fun r => f (r 0) (r ∘ Nat.succ)) =
      Game.wins n (f false) + Game.wins n (f true) := by
  have shift (i : Nat) : i.testBit ∘ Nat.succ = (i/2).testBit := by
    funext j
    exact Nat.testBit_succ i j
  unfold Game.wins
  rw [Nat.pow_succ']
  generalize 2^n = m
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [shift] at ih
    simp only [Nat.mul_succ,List.range_succ,List.countP_append,List.countP_singleton,ih,shift]
    rw [show (2*m).testBit 0 = false by simp [Nat.testBit_zero],
      show (2*m+1).testBit 0 = true by simp [Nat.testBit_zero],
      show 2*m/2 = m by omega,show (2*m+1)/2 = m by omega]
    omega

abbrev History := List (Bits × Bool)

structure Risk (limit fee : Nat) where
  score : History → Nat
  empty : score [] = 0
  step : ∀ t : History, t.length < limit → ∀ k, t.lookup k = none →
    score ((k,false)::t) + score ((k,true)::t) ≤ 2 * (score t + fee)

namespace Risk
variable {limit fee : Nat}

private theorem holds (m : Nat) (b : Bool) (threshold cost : Nat)
    (large : b = true → threshold ≤ cost) :
    Game.wins m (fun _ => b) * threshold ≤ 2^m * cost := by
  cases b with
  | false => simp [Game.wins]
  | true =>
    simp [Game.wins]
    exact large rfl

private theorem spend (risk : Risk limit fee) (t : History) (n : Nat) :
    risk.score t + n*fee ≤ risk.score t + (n+1)*fee :=
  Nat.add_le_add_left (Nat.mul_le_mul_right fee (Nat.le_succ n)) _

theorem bound (risk : Risk limit fee) {f : Read Bool} {n : Nat} (path : Reads n f)
    (t : History) (m threshold : Nat) (limitOk : t.length + n ≤ limit) (room : n ≤ m)
    (large : ∀ r, (f ⟨r,t⟩).1 = true → threshold ≤ risk.score (f ⟨r,t⟩).2.table) :
    Game.wins m (fun r => (f ⟨r,t⟩).1) * threshold ≤
      2^m * (risk.score t + n*fee) := by
  induction path generalizing t m with
  | result b n =>
    exact holds m b threshold _ (fun h =>
      (large (fun _ => false) h).trans (Nat.le_add_right _ _))
  | @query n k next _ ih =>
    cases saved : t.lookup k with
    | some b =>
      have hit (r : Coins) : (bit k >>= next) ⟨r,t⟩ = next b ⟨r,t⟩ := by
        change next (bit k ⟨r,t⟩).1 (bit k ⟨r,t⟩).2 = _
        simp [bit,Oracle.answer,saved]
      simp only [hit] at large ⊢
      exact (ih b t m (by omega) (by omega) large).trans
        (Nat.mul_le_mul_left _ (spend risk t n))
    | none =>
      cases m with
      | zero => omega
      | succ m =>
        let branch := fun b r => next b ⟨r,(k,b)::t⟩
        have miss (r : Coins) : (bit k >>= next) ⟨r,t⟩ = branch (r 0) (r ∘ Nat.succ) := by
          change next (bit k ⟨r,t⟩).1 (bit k ⟨r,t⟩).2 = _
          simp [bit,Oracle.answer,saved,branch]
        simp only [miss] at large ⊢
        have both (b : Bool) : Game.wins m (fun r => (branch b r).1) * threshold ≤
            2^m * (risk.score ((k,b)::t) + n*fee) := by
          refine ih b _ _ (by simp only [List.length_cons]; omega) (by omega) ?_
          intro r
          exact large (fun | 0 => b | i+1 => r i)
        rw [halves m (fun b r => (branch b r).1),Nat.add_mul]
        refine (Nat.add_le_add (both false) (both true)).trans ?_
        rw [← Nat.mul_add,Nat.pow_succ,Nat.mul_assoc]
        apply Nat.mul_le_mul_left
        have := risk.step t (by omega) k saved
        rw [Nat.succ_mul n fee]
        omega

end Risk
end Uxn.ZK.Proof.RO

import ZKVM.Proof.Compute.Vector

/-!
Power-of-two sizes in unary are materialized only when the result
has a polynomial bound. A logarithm can be computed by repeated
doubling, stopping growth as soon as the next power would exceed
the input.
-/
namespace Uxn.ZK.Proof.Compute
variable {I : Type} {e : Env I} {n : I → Nat}

theorem Count.pow2 (a : Count e n) (bound : Poly e.scale (fun i => 2^n i)) :
    Count e (fun i => 2^n i) := by
  refine a.iterate (fun _ j => unary (2^j)) (Count.const _ 1)
    ⟨_,bound,fun _ _ le => ?_⟩ ?_
  · rw [unary_length]
    exact Nat.pow_le_pow_right (by decide) le
  intro J d f t _ _ _ acc
  exact (Count.add acc acc).congr fun _ => by simp [Nat.pow_succ,Nat.mul_two]

private def step (n t : Nat) := min t n.log2

private theorem step_bound (n t : Nat) : 2^(step n t + 1) ≤ (n+1)*2 := by
  rw [Nat.pow_succ]
  apply Nat.mul_le_mul_right
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) (min_le_right _ _)).trans ?_
  by_cases h : n = 0
  · subst n; decide
  · exact (Nat.log2_self_le h).trans (Nat.le_succ _)

private theorem step_next (n t : Nat) : step n (t+1) =
    if decide (2^(step n t+1) ≤ n) then step n t+1 else step n t := by
  by_cases h : n = 0
  · subst n; simp [step]
  · simp only [decide_eq_true_eq,← Nat.le_log2 h]
    unfold step
    split <;> omega

theorem Count.log2 (a : Count e n) : Count e (fun i => (n i).log2) := by
  suffices h : Count e (fun i => step (n i) (n i)) by
    simpa only [step,Nat.min_eq_right (Nat.log2_le_self _)] using h
  refine a.iterate (fun i t => unary (step (n i) t)) (Count.const _ 0)
    ⟨_,a.bound,fun _ _ le => ?_⟩ ?_
  · rw [unary_length]
    exact (min_le_left ..).trans le
  intro J d f t access _ _ acc
  have v := a.pull access
  have q : Count d (fun j => step (n (f j)) (t j)) := acc
  have cap := (v.succ.bound.mul (Poly.const 2)).mono (fun j => step_bound (n (f j)) (t j))
  exact (((q.succ.pow2 cap).le v).select q.succ q).congr fun j =>
    congrArg unary (step_next (n (f j)) (t j)).symm

end Uxn.ZK.Proof.Compute

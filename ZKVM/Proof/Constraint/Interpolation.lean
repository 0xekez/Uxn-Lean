import ZKVM.Proof.Constraint.Division

/-!
Interpolation as an existence and uniqueness statement for the
private rows and for any subset of opened positions. No full-domain
interpolation is executed by the verifier.
-/
namespace Uxn.ZK.Proof.Constraint
open Polynomial Finset

variable {I K : Type} [Field K] {x : I → K}

theorem interpolate_on (inj : Function.Injective x) (s : Finset I) (v : I → K) :
    ∃ p : K[X], p.natDegree ≤ s.card-1 ∧ ∀ i ∈ s, p.eval (x i) = v i := by
  classical
  induction s using Finset.induction_on generalizing v with
  | empty => exact ⟨0,by simp,by simp⟩
  | @insert i s fresh ih =>
    by_cases empty : s = ∅
    · subst s
      exact ⟨C (v i),by simp,by simp⟩
    have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
    obtain ⟨q,small,values⟩ := ih (fun j => (v j-v i)/(x j-x i))
    refine ⟨C (v i)+(X-C (x i))*q,?_,?_⟩
    · rw [card_insert_of_notMem fresh,Nat.add_sub_cancel]
      refine (natDegree_add_le ..).trans (max_le (by simp) (natDegree_mul_le.trans ?_))
      rw [natDegree_X_sub_C]
      omega
    · intro j mem
      rw [eval_add,eval_C,eval_mul,eval_sub,eval_X,eval_C]
      rcases mem_insert.mp mem with rfl|hit
      · simp
      · have ne : x j ≠ x i := fun eq => fresh (inj eq ▸ hit)
        rw [values j hit,mul_div_cancel₀ _ (sub_ne_zero.mpr ne)]
        exact add_sub_cancel _ _

variable [Fintype I]

theorem interpolate (inj : Function.Injective x) (pos : 0 < Fintype.card I) (v : I → K) :
    ∃ p : K[X], p.natDegree < Fintype.card I ∧ ∀ i, p.eval (x i) = v i := by
  obtain ⟨p,small,values⟩ := interpolate_on inj univ v
  rw [card_univ] at small
  exact ⟨p,by omega,fun i => values i (mem_univ _)⟩

theorem unique {p q : K[X]} (inj : Function.Injective x)
    (dp : p.natDegree < Fintype.card I) (dq : q.natDegree < Fintype.card I)
    (eq : ∀ i, p.eval (x i) = q.eval (x i)) : p = q := by
  apply sub_eq_zero.mp
  refine zero_of_nodes inj (lt_of_le_of_lt (natDegree_sub_le ..) (max_lt dp dq)) ?_
  intro i
  rw [eval_sub,eq,sub_self]

end Uxn.ZK.Proof.Constraint

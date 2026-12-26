import ZKVM.Proof.Constraint.Recover

/-! Divisibility by a monic polynomial with a full set of distinct roots. -/
namespace Uxn.ZK.Proof.Constraint
open Polynomial Finset

variable {K I : Type} [Field K] {z p : K[X]}

theorem zero_of_nodes [Fintype I] {x : I → K} (inj : Function.Injective x)
    (small : p.natDegree < Fintype.card I) (zero : ∀ i, p.eval (x i) = 0) : p = 0 := by
  classical
  by_contra ne
  have le : Fintype.card I ≤ p.natDegree := by
    rw [← card_univ]
    refine le_trans ?_ (Multiset.toFinset_card_le p.roots |>.trans (card_roots' p))
    apply card_le_card_of_injOn x _ inj.injOn
    intro i _
    rw [mem_coe,Multiset.mem_toFinset,mem_roots ne]
    exact zero i
  exact not_lt_of_ge le small

theorem divisible [Fintype I] {x : I → K} (inj : Function.Injective x)
    (monic : z.Monic) (degree : z.natDegree = Fintype.card I) (pos : 0 < Fintype.card I)
    (roots : ∀ i, z.eval (x i) = 0) (zero : ∀ i, p.eval (x i) = 0) :
    p = z * (p /ₘ z) := by
  have ne : z ≠ 1 := by intro eq; simp [eq] at degree; omega
  have small := natDegree_modByMonic_lt p monic ne
  rw [degree] at small
  have step := modByMonic_add_div p z
  have rem : p %ₘ z = 0 := by
    refine zero_of_nodes inj small (fun i => ?_)
    have eq := congrArg (Polynomial.eval (x i)) step
    simpa only [eval_add,eval_mul,roots,zero,zero_mul,add_zero] using eq
  rwa [rem,zero_add,eq_comm] at step

end Uxn.ZK.Proof.Constraint

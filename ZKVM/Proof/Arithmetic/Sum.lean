import ZKVM.Proof.Arithmetic.Value

/-! Compute a polynomial number of field additions with a single
field element as the accumulator. -/
namespace Uxn.ZK.Proof.Arithmetic
open Proximity Compute Finset

private def partialSum {n : Nat} {K : Type} [AddCommMonoid K] (v : Fin n → K) (t : Nat) :=
  ∑ i, if i.val < t then v i else 0

private theorem next {n : Nat} {K : Type} [AddCommMonoid K] (v : Fin n → K)
    (i : Fin n) : partialSum v (i.val+1) = partialSum v i.val + v i := by
  have single : (∑ j, if j = i then v j else 0) = v i := by simp
  unfold partialSum
  conv_rhs => rhs; rw [← single]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> first | omega | simp

theorem Value.sum {I : Type} {e : Env I} {f : I → Binary} {n : I → Nat}
    (w : Width e f) (count : Count e n) (v : (i : I) → Fin (n i) → (f i).K)
    (term : ∀ {J : Type} {d : Env J} (a : J → I) (j : (u : J) → Fin (n (a u))),
      Access e d a → Count d (fun u => (j u).val) →
        Value d (fun u => f (a u)) (fun u => v (a u) (j u))) :
    Value e f (fun i => ∑ j, v i j) := by
  let state := fun i t => (f i).write (partialSum (v i) t)
  have start : Computes e (fun i => state i 0) := by
    simp only [state,partialSum,Nat.not_lt_zero,if_false,sum_const_zero]
    exact zero w
  have size : Short e n state :=
    ⟨_,w.bound,fun i _ _ => ((f i).write_length _).le⟩
  have last : Computes e (fun i => state i (n i)) := by
    refine count.iterate state start size ?_
    intro J d a t access idx lt data
    let j : (u : J) → Fin (n (a u)) := fun u => ⟨t u,lt u⟩
    have acc : Value d (fun u => f (a u)) (fun u => partialSum (v (a u)) (t u)) := data
    exact (acc.add (term a j access idx)).eq (fun u => (next (v (a u)) (j u)).symm)
  exact last.congr fun i => by simp [state,partialSum]

end Uxn.ZK.Proof.Arithmetic

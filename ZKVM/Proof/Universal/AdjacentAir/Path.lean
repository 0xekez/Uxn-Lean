import ZKVM.Proof.Universal.AdjacentAir

/-! Reading a linked accumulator column in row order gives exactly
the running-product predicate used in the permutation theorem. -/
namespace Uxn.ZK.Proof.Universal.AdjacentAir
open Cpu.Air Adjacent
variable {K : Type} [Field K] {h n : Nat}

private theorem path (z last : K) (xs before after : Lane K (n+1))
    (link : ∀ i j : Fin (n+1), i.val+1 = j.val → after i = before j) :
    Accumulates z (List.ofFn xs) (List.ofFn after) (before 0) last ↔
      (∀ i, after i = before i * (z - xs i)) ∧ after (Fin.last n) = last := by
  induction n with
  | zero =>
    rw [List.ofFn_succ (f := xs),List.ofFn_succ (f := after),List.ofFn_zero,List.ofFn_zero,Accumulates,Accumulates]
    simp [Fin.forall_fin_succ,eq_comm]
  | succ n ih =>
    have tail := ih (xs ∘ Fin.succ) (before ∘ Fin.succ) (after ∘ Fin.succ)
      (fun i j eq => link i.succ j.succ (congrArg Nat.succ eq))
    rw [show (before ∘ Fin.succ) 0 = after 0 from (link 0 (Fin.succ 0) rfl).symm] at tail
    rw [List.ofFn_succ (f := xs),List.ofFn_succ (f := after),Accumulates,Fin.forall_fin_succ,and_assoc]
    exact and_congr_right fun _ => tail

theorem scan_iff (z last : K) (xs before after : Lane K (2^h))
    (init : before (start h) = 1)
    (link : ∀ (i : Fin (2^h)) (next : i.val+1 < 2^h), after i = before ⟨i.val+1,next⟩) :
    Accumulates z (List.ofFn xs) (List.ofFn after) 1 last ↔
      (∀ i, after i = before i * (z - xs i)) ∧ after (stop h) = last := by
  have general {n : Nat} (a b : Fin n) (lo : a.val = 0) (hi : b.val+1 = n)
      (xs before after : Lane K n) (init : before a = 1)
      (link : ∀ (i : Fin n) (next : i.val+1 < n), after i = before ⟨i.val+1,next⟩) :
      Accumulates z (List.ofFn xs) (List.ofFn after) 1 last ↔
      (∀ i, after i = before i * (z - xs i)) ∧ after b = last := by
    cases n with
    | zero => exact Fin.elim0 a
    | succ n =>
      have ea : a = 0 := Fin.ext lo
      have eb : b = Fin.last n := Fin.ext (Nat.succ.inj hi)
      rw [← init,ea,eb]
      apply path
      intro i j eq
      rw [link i (by omega)]
      exact congrArg before (Fin.ext eq)
  exact general (start h) (stop h) rfl
    (Nat.sub_add_cancel (Nat.two_pow_pos h)) xs before after init link

end Uxn.ZK.Proof.Universal.AdjacentAir

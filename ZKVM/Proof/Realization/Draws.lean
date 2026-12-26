import ZKVM.Proof.Uniform.Total

/-!
A machine consumes one random bit per tick, including ticks that
ignore it. An injective schedule for the bits actually used preserves
every joint output statistic on sufficiently long finite tapes.
-/
namespace Uxn.ZK.Proof.Realization
open Uniform Proximity Finset

variable {X Y : Type}

def Draws (f g : Coins → X) : Prop :=
  ∃ k : Nat, ∃ atTick : Fin k → Nat, Function.Injective atTick ∧
    ∀ r s : Coins, (∀ i, r (atTick i) = s i.val) → f r = g s

namespace Draws
variable {f g : Coins → X}

theorem map (h : Draws f g) (j : X → Y) :
    Draws (fun r => j (f r)) (fun r => j (g r)) := by
  obtain ⟨k,t,inj,eq⟩ := h
  exact ⟨k,t,inj,fun r s e => congrArg j (eq r s e)⟩

private theorem sum_get {m k : Nat} (l : Lens (VectorBits m) (VectorBits k))
    (j : VectorBits k → Nat) :
    (∑ x, j (l.get x)) * 2^k = 2^m * ∑ y, j y := by
  have e := Equiv.sum_comp l.swap (fun z => j z.2)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at e
  simpa only [Lens.swap,Equiv.coe_fn_mk,sum_const,card_univ,smul_eq_mul,
    ← Finset.mul_sum,Cube.card_bits,mul_comm _ (2^k)] using e

theorem count (h : Draws f g) :
    ∃ b, ∀ m ≥ b, ∀ j : X → Nat,
      tally m (fun r => j (f r)) = tally m (fun r => j (g r)) := by
  obtain ⟨k,t,inj,eq⟩ := h
  refine ⟨max k ((univ.sup t)+1),fun m hm j => ?_⟩
  have fits (i : Fin k) : t i < m :=
    lt_of_le_of_lt (le_sup (mem_univ i)) (by omega)
  have range (i : Fin k) : i.val < m := i.isLt.trans_le (by omega)
  let a := coordinates t inj fits
  let b := coordinates (fun i => (i : Fin k).val) Fin.val_injective range
  have left (x : VectorBits m) : f (tape x) = g (tape (a.get x)) := by
    apply eq
    intro i
    have look (z : VectorBits k) : tape z i.val = z i := by simp [tape]
    rw [look]
    rfl
  have right (x : VectorBits m) : g (tape x) = g (tape (b.get x)) := by
    let y := a.put x (b.get x)
    have same : a.get y = b.get x := a.get_put ..
    have e : f (tape y) = g (tape x) := eq _ _ (congrFun same)
    rw [← e,left,same]
  apply Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos k)
  refine Eq.trans ?_ (Eq.trans ((sum_get a (fun z => j (g (tape z)))).trans
    (sum_get b (fun z => j (g (tape z)))).symm) ?_)
  · simp only [tally,left]
  · exact congrArg (· * 2^k) (sum_congr rfl fun x _ => congrArg j (right x).symm)

end Draws
end Uxn.ZK.Proof.Realization

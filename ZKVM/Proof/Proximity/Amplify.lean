import ZKVM.Proof.Proximity.Schedule

/-!
Sampling with replacement. For a set omitting at least a 1/M
fraction of the domain, at most 2^(-n) of the vectors of M·n
independent indices lie wholly inside the set.
-/
namespace Uxn.ZK.Proof.Proximity
open Finset
open scoped Classical

private theorem binomial (a j : Nat) :
    a^(j+1) + (j+1)*a^j ≤ (a+1)^(j+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.pow_succ (a+1) (j+1)]
    refine le_trans ?_ (Nat.mul_le_mul_right _ ih)
    rw [Nat.pow_succ a (j+1),Nat.pow_succ a j]
    exact (Nat.le_add_right _ ((j+1)*a^j)).trans_eq (by ring)

theorem halve (a : Nat) : a^(a+1)*2 ≤ (a+1)^(a+1) := by
  refine le_trans ?_ (binomial a a)
  rw [Nat.pow_succ]
  exact (Nat.le_add_right _ (a^a)).trans_eq (by ring)

theorem amplify {x m d : Nat} (pos : 0 < m) (frac : x+d ≤ m*d) (n : Nat) :
    x^(m*n)*2^n ≤ (m*d)^(m*n) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [Nat.succ_mul] at frac
  have base : x^(a+1)*2 ≤ ((a+1)*d)^(a+1) := by
    refine (Nat.mul_le_mul_right 2 (Nat.pow_le_pow_left (show x ≤ a*d by omega) _)).trans ?_
    rw [Nat.mul_pow,Nat.mul_right_comm,Nat.mul_pow]
    exact Nat.mul_le_mul_right _ (halve _)
  rw [Nat.pow_mul,Nat.pow_mul,← Nat.mul_pow]
  exact Nat.pow_le_pow_left base _

variable {I : Type} [Fintype I]

noncomputable def inside (s : Finset I) (q : Nat) : Finset (Fin q → I) :=
  univ.filter (fun f => ∀ i, f i ∈ s)

theorem inside_mem {s : Finset I} {q : Nat} {f : Fin q → I} (all : ∀ i, f i ∈ s) :
    f ∈ inside s q := mem_filter.mpr ⟨mem_univ _,all⟩

theorem inside_count (s : Finset I) (q : Nat) : (inside s q).card ≤ s.card^q := by
  let into : ↥(inside s q) → (Fin q → ↥s) :=
    fun f i => ⟨f.val i,(mem_filter.mp f.property).2 i⟩
  have inj : Function.Injective into := by
    intro f g eq
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun eq i)
  have le := Fintype.card_le_of_injective into inj
  rwa [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Fintype.card_coe] at le

theorem sample_bound (s : Finset I) (n m d : Nat) (pos : 0 < m)
    (frac : s.card+d ≤ m*d) : (inside s (m*n)).card * 2^n ≤ (m*d)^(m*n) :=
  (Nat.mul_le_mul_right _ (inside_count ..)).trans (amplify pos frac n)

end Uxn.ZK.Proof.Proximity

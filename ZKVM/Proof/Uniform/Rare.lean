import ZKVM.Proof.Uniform.Lens

/-!
Finite counting for the comparison run. If the candidate guesses
are unchanged on resampling a block, each guess costs at most one
out of all the possible values of the block.
-/
namespace Uxn.ZK.Proof.Uniform
open Finset Proximity
open scoped Classical

noncomputable def flag (p : Prop) : Nat := if p then 1 else 0

def Rare {X : Type} [Fintype X] (n fee : Nat) (bad : X → Prop) :=
  (∑ x, flag (bad x)) * 2^n ≤ Fintype.card X * fee

namespace Rare
variable {X I : Type} [Fintype X] {n c e : Nat} {bad other : X → Prop}

theorem cover (small : Rare n c bad) (sub : ∀ x, other x → bad x) : Rare n c other := by
  apply le_trans (Nat.mul_le_mul_right _ (sum_le_sum (s := univ) _)) small
  intro i _
  by_cases hit : other i
  · simp [flag,hit,sub i hit]
  · simp [flag,hit]

theorem weaken (small : Rare n c bad) (le : c ≤ e) : Rare n e bad :=
  Nat.le_trans small (Nat.mul_le_mul_left _ le)

theorem union (left : Rare n c bad) (right : Rare n e other) :
    Rare n (c+e) (fun x => bad x ∨ other x) := by
  have add : (∑ x, flag (bad x ∨ other x)) ≤ ∑ x, flag (bad x) + ∑ x, flag (other x) := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro x _
    unfold flag
    split_ifs <;> first | omega | tauto
  unfold Rare
  apply le_trans (Nat.mul_le_mul_right _ add)
  rw [Nat.add_mul,Nat.mul_add]
  exact Nat.add_le_add left right

theorem any [Fintype I] (f : I → X → Prop) (each : ∀ i, Rare n c (f i)) :
    Rare n (Fintype.card I * c) (fun x => ∃ i, f i x) := by
  have bound (x) : flag (∃ i, f i x) ≤ ∑ i, flag (f i x) := by
    by_cases hit : ∃ i, f i x
    · obtain ⟨i,yes⟩ := hit
      apply le_trans _ (single_le_sum (f := fun i => flag (f i x)) (fun _ _ => Nat.zero_le _)
        (mem_univ i))
      simp [flag,yes,show ∃ j, f j x from ⟨i,yes⟩]
    · simp [flag,hit]
  unfold Rare
  apply le_trans (Nat.mul_le_mul_right _ (sum_le_sum fun x _ => bound x))
  rw [sum_comm,sum_mul]
  apply le_trans (sum_le_sum fun i _ => each i)
  rw [sum_const,card_univ,smul_eq_mul,Nat.mul_left_comm]

theorem guess (p : Lens X (VectorBits n)) (ys : X → List Bits)
    (size : ∀ x, (ys x).length ≤ c) (stable : ∀ x v, ys (p.put x v) = ys x) :
    Rare n c (fun x => List.ofFn (p.get x) ∈ ys x) := by
  let hit := fun x => flag (List.ofFn (p.get x) ∈ ys x)
  have exchange := Equiv.sum_comp p.swap (fun x => hit x.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at exchange
  change (∑ x, ∑ v, hit (p.put x v)) = (∑ x, ∑ _ : VectorBits n, hit x) at exchange
  simp only [sum_const,card_univ,smul_eq_mul,Cube.card_bits,← mul_sum] at exchange
  change (∑ x, hit x) * 2^n ≤ _
  rw [Nat.mul_comm,← exchange]
  have bound (x : X) : (∑ v, hit (p.put x v)) ≤ c := by
    simp only [hit,flag,stable,Lens.get_put,sum_boole,Nat.cast_id]
    refine le_trans (card_le_card_of_injOn List.ofFn ?_ List.ofFn_injective.injOn)
      ((List.toFinset_card_le (ys x)).trans (size x))
    intro v hv
    exact List.mem_toFinset.mpr (mem_filter.mp hv).2
  apply le_trans (sum_le_sum fun i _ => bound i)
  rw [sum_const,card_univ,smul_eq_mul]

end Rare
end Uxn.ZK.Proof.Uniform

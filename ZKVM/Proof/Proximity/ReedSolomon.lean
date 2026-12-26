import ZKVM.Proof.Proximity.Distance

/-!
Reed–Solomon words on an arbitrary injective evaluation domain.
Here d is the inclusive degree bound. Distinct words agree on
at most d evaluation points.
-/
namespace Uxn.ZK.Proof.Proximity
open Polynomial Finset
open scoped Classical
noncomputable section
variable {I K : Type} [Field K] {points : I → K} {d r : Nat}

def rs (points : I → K) (d : Nat) : Space I K where
  carrier x := ∃ p : K[X], p.natDegree ≤ d ∧ ∀ i, x i = p.eval (points i)
  zero_mem' := ⟨0,by simp,by simp⟩
  add_mem' := by
    rintro x y ⟨p,hp,px⟩ ⟨q,hq,qy⟩
    exact ⟨p+q,(natDegree_add_le ..).trans (max_le hp hq),
      fun i => by simp only [Pi.add_apply,px,qy,eval_add]⟩
  smul_mem' := by
    rintro a x ⟨p,hp,px⟩
    exact ⟨C a * p,(natDegree_C_mul_le ..).trans hp,
      fun i => by simp [px]⟩

variable [Fintype I]

theorem rs_agree (inj : Function.Injective points)
    {x y : I → K} (hx : x ∈ rs points d) (hy : y ∈ rs points d) (ne : x ≠ y) :
    (univ.filter fun i => x i = y i).card ≤ d := by
  obtain ⟨p,hp,px⟩ := hx
  obtain ⟨q,hq,qy⟩ := hy
  have diff : p ≠ q := by
    intro eq
    apply ne
    funext i
    rw [px,qy,eq]
  have deg := (natDegree_sub_le p q).trans (max_le hp hq)
  refine le_trans ?_ ((Multiset.toFinset_card_le (p-q).roots).trans
    ((card_roots' _).trans deg))
  refine card_le_card_of_injOn points ?_ inj.injOn
  intro i hi
  have eq := (mem_filter.mp hi).2
  rw [px,qy] at eq
  rw [Finset.mem_coe,Multiset.mem_toFinset,mem_roots (sub_ne_zero.mpr diff)]
  exact show (p-q).eval (points i) = 0 by rw [eval_sub,eq,sub_self]

theorem rs_separated (inj : Function.Injective points) (room : r+d < Fintype.card I) :
    Separated (rs points d) r := by
  intro x y hx hy small
  by_contra ne
  have agree := rs_agree inj hx hy ne
  have total := card_filter_add_card_filter_not (s := univ) (fun i => x i = y i)
  rw [card_univ] at total
  simp only [distance,misses,ne_eq] at small
  omega

end
end Uxn.ZK.Proof.Proximity

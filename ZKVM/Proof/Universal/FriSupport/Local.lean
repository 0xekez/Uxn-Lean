import ZKVM.Proof.Proximity.Fold
import ZKVM.Proof.Proximity.Lines

/-!
A fold that passes at a coordinate must recover both source values there.
If two challenges have nearby codewords, interpolation and code distance
determine the nearby word for every further challenge. A pair of distinct
affine lines can agree at just one challenge per target coordinate.
-/
namespace Uxn.ZK.Proof.Proximity
open Finset
open scoped Classical
variable {I K : Type} [Fintype I] [Field K] {C : Space I K} {r : Nat}

private theorem cancellations (x y u v : I → K) :
    ∃ bad : Finset K, bad.card ≤ Fintype.card I ∧
      ∀ z ∉ bad, ∀ i, line x y z i = line u v z i → pair x y i = pair u v i := by
  let root (i : I) := Classical.epsilon (fun z => line x y z i = line u v z i)
  refine ⟨univ.image root, card_image_le.trans_eq card_univ, ?_⟩
  intro z out i hit
  have ne : z ≠ root i := fun eq => out (mem_image.mpr ⟨i,mem_univ i,eq.symm⟩)
  exact lines_meet ne hit
    (Classical.epsilon_spec (show ∃ a, line x y a i = line u v a i from ⟨z,hit⟩))

/-- Outside the exceptional challenges, every coordinate agreeing with
the nearby word agrees with both coefficient words before taking the line. -/
theorem line_support (x y : I → K) (sep : Separated C (3*r)) :
    ∃ bad : Finset K, bad.card ≤ Fintype.card I + 1 ∧ ∀ z ∉ bad, ∀ w ∈ C,
      distance (line x y z) w ≤ r →
        ∃ u ∈ C, ∃ v ∈ C, w = line u v z ∧
          ∀ i, line x y z i = w i → pair x y i = pair u v i := by
  by_cases one : ∃ a, Near C r (line x y a)
  · obtain ⟨a,va,ma,ca⟩ := one
    by_cases two : ∃ b, a ≠ b ∧ Near C r (line x y b)
    · obtain ⟨b,ne,vb,mb,cb⟩ := two
      obtain ⟨u,hu,v,hv,rfl,rfl⟩ := through ma mb ne
      obtain ⟨bad,size,agree⟩ := cancellations x y u v
      refine ⟨bad,Nat.le_succ_of_le size,?_⟩
      intro z out w mem close
      have near := line_consistent sep hu hv ne ca cb (z := z) ⟨w,mem,close⟩
      have eq : w = line u v z := by
        apply sep mem (line_mem hu hv z)
        apply le_trans (triangle w (line x y z) _)
        rw [distance_symm w]
        omega
      exact ⟨u,hu,v,hv,eq,by rw [eq]; exact agree z out⟩
    · refine ⟨{a},by simp,?_⟩
      intro z out w mem close
      exact (two ⟨z,fun eq => out (mem_singleton.mpr eq.symm),w,mem,close⟩).elim
  · exact ⟨∅,by simp,fun z _ w mem close => (one ⟨z,w,mem,close⟩).elim⟩

theorem slope_exceptions (x y : I → K) (sep : Separated C (3*r)) :
    ∃ bad : Finset K, bad.card ≤ Fintype.card I + 1 ∧ ∀ z ∉ bad, ∀ v ∈ C,
      distance (line x y z) v ≤ r → ∃ u ∈ C, ∀ i, line x y z i = v i → y i = u i := by
  obtain ⟨bad,size,ok⟩ := line_support x y sep
  refine ⟨bad,size,?_⟩
  intro z out w mem close
  obtain ⟨_,_,v,hv,_,agree⟩ := ok z out w mem close
  exact ⟨v,hv,fun i hit => congrArg Prod.snd (agree i hit)⟩

namespace Projection
variable {J : Type} [Fintype J] {x : I → K} {y : J → K} (s : Projection x y)

def Supports (f : I → K) (r d : Nat) (z : K) :=
  ∀ v ∈ rs y d, distance (s.fold f z) v ≤ r →
    ∃ u ∈ rs x (2*d+1), ∀ i, s.fold f z (s.slots i).1 = v (s.slots i).1 → f i = u i

omit [Fintype I] in
theorem support_exceptions (f : I → K) {r d : Nat} (sep : Separated (rs y d) (3*r)) :
    ∃ bad : Finset K, bad.card ≤ Fintype.card J + 1 ∧ ∀ z ∉ bad, s.Supports f r d z := by
  obtain ⟨bad,size,ok⟩ := line_support (s.base f) (s.slope f) sep
  refine ⟨bad,size,?_⟩
  intro z out w mem close
  obtain ⟨u,hu,v,hv,_,agree⟩ := ok z out w mem close
  refine ⟨_,s.expand_mem hu hv,?_⟩
  intro i hit
  have same := agree (s.slots i).1 hit
  simp only [pair,Prod.mk.injEq] at same
  calc
    _ = s.expand (s.base f) (s.slope f) i := congrFun (s.expand_fold f).symm i
    _ = _ := by rw [expand,expand,same.1,same.2]

end Projection
end Uxn.ZK.Proof.Proximity

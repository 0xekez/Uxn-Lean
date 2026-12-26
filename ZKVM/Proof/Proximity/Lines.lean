import ZKVM.Proof.Proximity.Distance

/-!
Interpolate the two candidate codewords at two distinct challenges.
If the code separates words within three error radii, every other
close word on this line must be the corresponding interpolation.
-/
namespace Uxn.ZK.Proof.Proximity
open Finset
open scoped Classical
noncomputable section
variable {I K : Type} [Field K] {C : Space I K} {x y u v : I → K} {a b : K}

theorem through (ha : u ∈ C) (hb : v ∈ C) (ne : a ≠ b) :
    ∃ f ∈ C, ∃ g ∈ C, line f g a = u ∧ line f g b = v := by
  let g := (a-b)⁻¹ • (u-v)
  have mem := C.smul_mem (a-b)⁻¹ (C.sub_mem ha hb)
  refine ⟨u - a • g,C.sub_mem ha (C.smul_mem a mem),g,mem,sub_add_cancel _ _,?_⟩
  have eq : (a-b) • g = u-v := smul_inv_smul₀ (sub_ne_zero.mpr ne) _
  rw [sub_smul] at eq
  unfold line
  rw [sub_add,eq,sub_sub_cancel]

variable [Fintype I] {r : Nat}

theorem line_distance (ne : a ≠ b) (z : K) :
    distance (line x y z) (line u v z) ≤
      distance (line x y a) (line u v a) + distance (line x y b) (line u v b) := by
  apply le_trans _ (card_union_le (misses (line x y a) (line u v a))
    (misses (line x y b) (line u v b)))
  apply card_le_card
  intro i hit
  simp only [mem_misses,mem_union] at hit ⊢
  by_contra! same
  have pairEq := lines_meet ne same.1 same.2
  simp only [pair,Prod.mk.injEq] at pairEq
  exact hit (by rw [line_at,line_at,pairEq.1,pairEq.2])

theorem line_consistent (sep : Separated C (3*r)) (hu : u ∈ C) (hv : v ∈ C)
    (ne : a ≠ b) (ha : distance (line x y a) (line u v a) ≤ r)
    (hb : distance (line x y b) (line u v b) ≤ r) {z : K} (ok : Near C r (line x y z)) :
    distance (line x y z) (line u v z) ≤ r := by
  obtain ⟨w,mem,h⟩ := ok
  have close := (line_distance (x := x) (y := y) (u := u) (v := v) ne z).trans
    (Nat.add_le_add ha hb)
  have eq : w = line u v z := by
    apply sep mem (line_mem hu hv z)
    apply le_trans (triangle w (line x y z) _)
    rw [distance_symm w]
    omega
  exact eq ▸ h

end
end Uxn.ZK.Proof.Proximity

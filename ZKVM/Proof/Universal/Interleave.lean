import ZKVM.Proof.Universal.FriSupport.Local
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! One FRI proof for a whole matrix. Freeze every random weight except
one. Along this line only one cancellation per coordinate can hide a
discrepancy. Count these exceptional fibres by swapping one coordinate
with a spare coin. No independence is needed between the failure events
of different columns. -/
namespace Uxn.ZK.Proof.Universal.Interleave
open Proximity Finset
open scoped Classical
variable {J A I K : Type} [Fintype J] [Fintype A]

theorem fibre [DecidableEq J] (j : J) (bad : (J → A) → Prop) [DecidablePred bad] {limit : Nat}
    (bound : ∀ w, (univ.filter fun a => bad (Function.update w j a)).card ≤ limit) :
    (univ.filter bad).card * Fintype.card A ≤ Fintype.card (J → A) * limit := by
  let subset := fun w : J → A => univ.filter fun a => bad (Function.update w j a)
  let swap : (J → A) × A → (J → A) × A := fun p => (Function.update p.1 j p.2, p.1 j)
  have inv : Function.Involutive swap := by
    intro p
    simp [swap]
  let blocks := fun w : J → A => (subset w).image (Prod.mk w)
  calc
    _ = ((univ.filter bad) ×ˢ (univ : Finset A)).card := by rw [card_product,card_univ]
    _ ≤ (univ.biUnion blocks).card := by
      refine card_le_card_of_injOn swap ?_ inv.injective.injOn
      rintro ⟨w,a⟩ h
      have badw := (mem_filter.mp (mem_product.mp h).1).2
      exact mem_biUnion.mpr ⟨_,mem_univ _,mem_image.mpr ⟨w j,mem_filter.mpr
        ⟨mem_univ _,by simpa using badw⟩,rfl⟩⟩
    _ ≤ ∑ w, (blocks w).card := card_biUnion_le
    _ ≤ ∑ _ : J → A, limit := sum_le_sum fun w _ => card_image_le.trans (bound w)
    _ = _ := by simp

variable [Field K]

def mix (mask : I → K) (col : J → I → K) (w : J → K) (i : I) :=
  mask i + ∑ j, w j * col j i

theorem mix_update [DecidableEq J] (mask : I → K) (col : J → I → K) (w : J → K)
    (j : J) (z : K) :
    mix mask col (Function.update w j z) =
      line (mix mask col (Function.update w j 0)) (col j) z := by
  funext i
  have eq : (∑ a ∈ univ.erase j, Function.update w j z a * col a i) =
      ∑ a ∈ univ.erase j, Function.update w j 0 a * col a i := by
    apply sum_congr rfl
    intro a ha
    rw [Function.update_of_ne (mem_erase.mp ha).1,Function.update_of_ne (mem_erase.mp ha).1]
  rw [line_at,mix,mix,← sum_erase_add _ _ (mem_univ j),eq,
    ← sum_erase_add univ (fun a => Function.update w j 0 a * col a i) (mem_univ j)]
  simp [add_assoc]

variable [Fintype I] {C : Space I K} {r : Nat}

/-- The correction on a successful set is independent of the weights.
Near codewords are unique in this radius, so they may be chosen before
any challenge affecting the auxiliary columns. -/
noncomputable def correct (C : Space I K) (r : Nat) (x : I → K) :=
  if h : Near C r x then h.choose else (0 : I → K)

theorem correct_mem (C : Space I K) (r : Nat) (x : I → K) : correct C r x ∈ C := by
  unfold correct
  split
  · next h => exact h.choose_spec.1
  · exact C.zero_mem

theorem correct_eq (sep : Separated C (3*r)) {x y : I → K} (mem : y ∈ C)
    (close : distance x y ≤ r) : correct C r x = y := by
  have h : Near C r x := ⟨y,mem,close⟩
  rw [correct,dif_pos h]
  refine sep h.choose_spec.1 mem ((triangle _ x _).trans ?_)
  have := h.choose_spec.2
  rw [distance_symm]
  omega

def Supports (C : Space I K) (r : Nat) (x y : I → K) :=
  ∀ v ∈ C, distance x v ≤ r → ∀ i, x i = v i → y i = correct C r y i

theorem supported (sep : Separated C (3*r)) {x y : I → K}
    (h : ∀ v ∈ C, distance x v ≤ r → ∃ u ∈ C, ∀ i, x i = v i → y i = u i) :
    Supports C r x y := by
  intro v mem close
  obtain ⟨u,hu,eq⟩ := h v mem close
  have small : distance y u ≤ r := by
    apply le_trans _ close
    apply card_le_card
    exact fun i hi => mem_misses.mpr fun same => mem_misses.mp hi (eq i same)
  rw [correct_eq sep hu small]
  exact eq

def Safe (C : Space I K) (r : Nat) (mask : I → K) (col : J → I → K) (w : J → K) :=
  ∀ j, Supports C r (mix mask col w) (col j)

/-- Condition on every weight except one. Even if the mask is arbitrary,
success certifies proximity for the entire unmasked matrix on the very
same set of indices. -/
theorem exceptions [DecidableEq J] (sep : Separated C (3*r)) (mask : I → K) (col : J → I → K)
    {decode : A → K} (inj : Function.Injective decode) :
    ∃ bad : Finset (J → A), bad.card * Fintype.card A ≤
        Fintype.card (J → A) * (Fintype.card J * (Fintype.card I + 1)) ∧
      ∀ w ∉ bad, Safe C r mask col (decode ∘ w) := by
  let fail := fun (j : J) (w : J → A) => ¬ Supports C r (mix mask col (decode ∘ w)) (col j)
  let bad := fun j => univ.filter (fail j)
  have each (j : J) : (bad j).card * Fintype.card A ≤
      Fintype.card (J → A) * (Fintype.card I + 1) := by
    refine fibre (limit := Fintype.card I + 1) j (fail j) ?_
    intro w
    obtain ⟨s,bound,good⟩ := slope_exceptions
      (mix mask col (Function.update (decode ∘ w) j 0)) (col j) sep
    refine le_trans (card_le_card_of_injOn decode ?_ inj.injOn) bound
    intro a h
    by_contra out
    apply (mem_filter.mp h).2
    have reindex : decode ∘ Function.update w j a = Function.update (decode ∘ w) j (decode a) := by
      funext k
      by_cases eq : k = j
      · simp [eq]
      · simp [eq]
    rw [reindex,mix_update]
    exact supported sep (good _ out)
  refine ⟨univ.biUnion bad,?_,?_⟩
  · calc
      _ ≤ (∑ j, (bad j).card) * Fintype.card A := Nat.mul_le_mul_right _ card_biUnion_le
      _ ≤ ∑ _ : J, Fintype.card (J → A) * (Fintype.card I + 1) := by
        rw [sum_mul]
        exact sum_le_sum fun j _ => each j
      _ = _ := by simp [Nat.mul_left_comm]
  · intro w clean j
    by_contra no
    exact clean (mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,no⟩⟩)

omit [Fintype I] in
theorem mix_mem {mask : I → K} {col : J → I → K} (maskOk : mask ∈ C)
    (all : ∀ j, col j ∈ C) (w : J → K) : mix mask col w ∈ C := by
  have eq : mix mask col w = mask + ∑ j, w j • col j := by
    funext i
    simp [mix,Finset.sum_apply]
  rw [eq]
  exact C.add_mem maskOk (Submodule.sum_mem _ (fun j _ => C.smul_mem _ (all j)))

end Uxn.ZK.Proof.Universal.Interleave

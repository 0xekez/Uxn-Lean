import ZKVM.Proof.Uniform.Rare

/-!
Exclude collisions between independent blocks, and guesses from
an earlier transcript. One block is resampled at a time with the
other blocks kept fixed.
-/
namespace Uxn.ZK.Proof.Uniform
open Finset Proximity
open scoped Classical

variable {I X : Type} [Fintype I] {n : Nat}
    (p : I → Lens X (VectorBits n)) (denied : List Bits)

private def draws (x : X) (i : I) := List.ofFn ((p i).get x)

private noncomputable def targets (i : I) (x : X) :=
  denied ++ (univ.erase i).toList.map (draws p x)

private theorem target_size (i : I) (x : X) :
    (targets p denied i x).length ≤ denied.length + Fintype.card I := by
  rw [targets,List.length_append,List.length_map,length_toList]
  exact Nat.add_le_add_left (card_le_univ _) _

private theorem target_eq
    (independent : ∀ i j, i ≠ j → ∀ x v, (p j).get ((p i).put x v) = (p j).get x)
    (i : I) (x : X) (v : VectorBits n) :
    targets p denied i ((p i).put x v) = targets p denied i x := by
  unfold targets
  refine congrArg (denied ++ ·) (List.map_congr_left ?_)
  intro j mem
  rw [draws,draws,independent i j (mem_erase.mp (mem_toList.mp mem)).1.symm]

theorem distinct [Fintype X]
    (independent : ∀ i j, i ≠ j → ∀ x v, (p j).get ((p i).put x v) = (p j).get x) :
    Rare n (Fintype.card I * (denied.length + Fintype.card I))
      (fun x => ¬ View.Clear (fun i => List.ofFn ((p i).get x)) denied) := by
  apply Rare.cover (Rare.any (fun i x => draws p x i ∈ targets p denied i x)
    (fun i => Rare.guess (p i) _ (target_size p denied i) (target_eq p denied independent i)))
  intro x bad
  by_contra! safe
  apply bad
  constructor
  · intro i j same
    by_contra ne
    exact safe i (List.mem_append_right _ (List.mem_map.mpr
      ⟨j,mem_toList.mpr (mem_erase.mpr ⟨Ne.symm ne,mem_univ _⟩),same.symm⟩))
  · intro i hit
    exact safe i (List.mem_append_left _ hit)

end Uxn.ZK.Proof.Uniform

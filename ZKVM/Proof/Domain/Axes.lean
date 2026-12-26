import ZKVM.Proof.Domain.Cut
import ZKVM.Proof.Constraint.Vanish

/-!
A cube is determined by the images of its coordinate vectors.
Eliminating a direction via the projection agrees with cut on
the list of these images.
-/
namespace Uxn.ZK.Proof.Domain
open Proximity Finset
variable {f : Binary} {d : Nat}

def axis (j : Fin d) : VectorBits d := fun i => decide (j.val = i.val)

def axes (s : Cube f d) := List.ofFn fun j => s.point (axis j)

@[simp] theorem axes_length (s : Cube f d) : (axes s).length = d := List.length_ofFn

private theorem zero : axis (0 : Fin (d+1)) = Cube.push true (fun _ => false) := by
  funext i
  cases i using Fin.cases <;> simp [axis,Cube.push]

private theorem succ (j : Fin d) : axis j.succ = Cube.push false (axis j) := by
  funext i
  cases i using Fin.cases <;> simp [axis,Cube.push]

theorem axes_cons (s : Cube f (d+1)) :
    axes s = s.delta :: List.ofFn (fun j => s.point (Cube.push false (axis j))) := by
  rw [axes,List.ofFn_succ]
  simp only [succ,zero,Cube.delta]

theorem axes_drop (s : Cube f (d+1)) : axes s.drop = cut f (axes s) := by
  rw [cut,axes_cons,List.tail_cons,List.map_ofFn]
  rfl

theorem coordinates (s : Cube f d) (x : VectorBits d) :
    s.point x = ∑ i, if x i then s.point (axis i) else 0 := by
  have part (t : Finset (Fin d)) :
      (∑ i ∈ t, if x i then s.point (axis i) else 0) =
        s.point (fun j => if j ∈ t then x j else false) := by
    induction t using Finset.induction_on with
    | empty => simp [Cube.point_zero]
    | @insert i t outside ih =>
      rw [sum_insert outside,ih]
      have piece : (if x i then s.point (axis i) else 0) =
          s.point (fun j => if j = i then x j else false) := by
        cases h : x i
        · rw [if_neg (by decide : ¬false = true),← s.point_zero]
          apply congrArg s.point
          funext j
          split
          · next e => subst j; exact h.symm
          · rfl
        · rw [if_pos rfl]
          apply congrArg s.point
          funext j
          by_cases e : j = i
          · subst j; simp [axis,h]
          · simp [axis,e,show i.val ≠ j.val from fun h => e (Fin.ext h.symm)]
      rw [piece,← s.add]
      apply congrArg s.point
      funext j
      by_cases hit : j = i
      · subst j; simp [xorBits,outside]
      · simp [xorBits,hit]
  simpa using (part univ).symm

end Uxn.ZK.Proof.Domain

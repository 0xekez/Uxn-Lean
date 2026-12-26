import ZKVM.Proof.Matrix.Labels

/-! Compute the field offset of a public coset. -/
namespace Uxn.ZK.Proof.Batch
open Proximity Constraint Compute Uxn.ZK.Proof.Stream Arithmetic
open Uxn.ZK.Proof.Additive (Label embed label)

variable {I : Type} {u : Env I} {n b h : I → Nat}

theorem offset (pn : Count u n) (pb : Count u b) (ph : Count u h) (z : Label) :
    Value u (fun i => field (n i) (b i) (h i+1))
      (fun i => label (n i) (b i) (h i) z) := by
  let cube := Domain.domain pn pb ph
  have w := (Arithmetic.field pn pb ph.succ).width
  refine cube.point w (x := fun i => embed (b i) (h i) z) ?_
  refine Compute.ofFn cube.dim _ ?_
  intro J a g j access idx
  have pos := ((ph.add pb).pred).pull access
  have bit := (Computes.const a (List.ofFn z)).atBit (idx.sub pos)
  refine ((idx.lt pos).ite (Bit.const a false) bit).congr fun r => ?_
  simp only [decide_eq_true_eq]
  rw [embed]
  by_cases hit : (j r).val < h (g r)+b (g r)-1
  · rw [if_pos hit,if_pos (show (j r).val < dim (b (g r)) (h (g r)) from hit)]
  · have lt : (j r).val - (h (g r)+b (g r)-1) < (List.ofFn z).length := by
      rw [List.length_ofFn]
      have := (j r).isLt
      omega
    rw [if_neg hit,if_neg (show ¬(j r).val < dim (b (g r)) (h (g r)) from hit),
      List.getElem?_eq_getElem lt,List.getElem_ofFn]
    rfl

end Uxn.ZK.Proof.Batch

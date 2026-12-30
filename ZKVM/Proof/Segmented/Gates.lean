import ZKVM.Proof.Segmented.Gates.Selectors
import ZKVM.Proof.Segmented.Windows
import ZKVM.Proof.Segmented.Plan

/-! Evaluate all groups while one row is live. Share the precomputed
target transforms between the two quotient interpolations. -/
namespace Uxn.ZK.Proof.Segmented.Gates
open Universal Proximity Geometry Circuit Transform Uxn.ZK.Proof.Additive
open Streaming (Setup)

variable {n c h k l s : Nat}
variable (p : Setup c h) (v : Circuit n c h k l s) (alpha z : Scalar c h)
  (x : Fin (k+l) → Streaming.Pair c h)

private def residuals {slots : Fin s → Row h} (g : Air (grid c slots) (Fin (k+l))) : Vector (DataAt c h) s :=
  let layout := Windows.storage c h
  let b := second c 0 (h+1)
  let t := third c 0 (h+1)
  let zero := Windows.score layout p z x 0 g
  let left := Windows.score layout p z x b g
  let right := Windows.score layout p z x t g
  Vector.ofFn fun j a =>
    if a = 0 then zero[j.val] else if a = b then left[j.val] else
      if a = t then right[j.val] else (Windows.score layout p z x a g)[j.val]

private theorem residuals_eq :
    residuals p z x (v.gates alpha) = Streaming.residuals (v.gates alpha) z p (Vector.ofFn x) := by
  simp only [residuals,Streaming.residuals,Windows.score_eq]

def outputs (r : Circuit.Randomness c h k l s) : Outputs c h s :=
  let u := Constraint.subspace c 0 (h+1)
  let t := label c 0 (h+1)
  let b := second c 0 (h+1)
  let left := Segmented.Plan.make u 0 b t
  let right := Segmented.Plan.next u b (third c 0 (h+1)) t left
  let values := residuals p z x (v.gates alpha)
  ⟨Stripe.generate (fun j => Engine.fastPieces left right values[j.val] (r.quotient j)),
    wordFreeze p r.left r.right⟩

theorem outputs_eq (r : Circuit.Randomness c h k l s) :
    outputs p v alpha z x r = Streaming.outputs p (v.gates alpha) z (Vector.ofFn x) r := by
  rw [outputs,residuals_eq,Segmented.Plan.next_eq,Segmented.Plan.make_eq]
  rfl

end Uxn.ZK.Proof.Segmented.Gates

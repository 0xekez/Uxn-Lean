import ZKVM.Proof.Universal.WordFold
import ZKVM.Proof.Universal.Streaming.Coefficients

/-! Score all shifts on a single coset before moving to the next one.
The score arrays have one column per shift, so the temporary transposed
trace only needs to survive one call of `score`. -/
namespace Uxn.ZK.Proof.Universal.Streaming
open Proximity Geometry Circuit Transform Uxn.ZK.Proof.Additive
variable {c h k l s : Nat} {slots : Fin s → Row h}

def target (t : Scalar c h) : Label :=
  if t = 0 then fun _ => false else if t = second c 0 (h+1) then unit 0 else unit 1

@[noinline] def slice (p : Setup c h) (x : Coefficients c h k) (b : Label) :
    Vector (Cells c h) k :=
  let q := p.targets.get b
  Stripe.generate fun j => wordInverse q.2 q.1 x[j.val].1 x[j.val].2

theorem slice_get (p : Setup c h) (x : Coefficients c h k) (b : Label) (j : Fin k) :
    (slice p x b)[j.val] = (dense p x)[j.val].get b := by
  simp only [slice,wordInverse_eq,Stripe.generate_eq,dense,Vector.getElem_ofFn,Table.get_build,transform]

private theorem cache_eq (p : Setup c h) (x : Coefficients c h k) (t : Scalar c h) :
    cosetCache (fun j _ => (slice p x (target t))[j.val]) t =
      cosetCache (atCosets (dense p x)) t := by
  simp only [cosetCache,slice_get,target,atCosets]
  split_ifs <;> rfl

variable (g : Air (grid c slots) (Fin k)) (z : Scalar c h)

@[noinline] def score (p : Setup c h) (x : Coefficients c h k) (t : Scalar c h) :
    Vector (Cells c h) s :=
  let columns := slice p x (target t)
  let cache := cosetCache (fun j _ => columns[j.val]) t
  Vector.ofFn (evalGroup g z cache)

theorem score_get (p : Setup c h) (x : Coefficients c h k) (j : Fin s) (t : Scalar c h) :
    (score g z p x t)[j.val] = rawGroup g z (atCosets (dense p x)) j t := by
  rw [← rawGroup_fast]
  simp only [score,Vector.getElem_ofFn,cache_eq,fastGroup]

def residuals (p : Setup c h) (x : Coefficients c h k) : Vector (DataAt c h) s :=
  let b := second c 0 (h+1)
  let t := third c 0 (h+1)
  let v₀ := score g z p x 0
  let v₁ := score g z p x b
  let v₂ := score g z p x t
  Vector.ofFn fun j a =>
    if a = 0 then v₀[j.val] else if a = b then v₁[j.val] else
      if a = t then v₂[j.val] else (score g z p x a)[j.val]

theorem residuals_get (p : Setup c h) (x : Coefficients c h k) (j : Fin s) :
    (residuals g z p x)[j.val] = rawGroup g z (atCosets (dense p x)) j := by
  funext t
  simp only [residuals,Vector.getElem_ofFn,score_get]
  split_ifs with eq eq eq <;> simp_all only

def outputs (p : Setup c h) (gate : Air (grid c slots) (Fin (k+l))) (a : Scalar c h)
    (x : Coefficients c h (k+l)) (r : Circuit.Randomness c h k l s) : Outputs c h s :=
  let u := Constraint.subspace c 0 (h+1)
  let t := label c 0 (h+1)
  let b := second c 0 (h+1)
  let left := normalizedMix u 0 b t
  let right := normalizedMix u b (third c 0 (h+1)) t
  let values := residuals gate a p x
  ⟨Stripe.generate (fun j => Engine.fastPieces left right values[j.val] (r.quotient j)),
    wordFreeze p r.left r.right⟩

theorem outputs_eq (p : Setup c h) (gate : Air (grid c slots) (Fin (k+l))) (a : Scalar c h)
    (x : Coefficients c h (k+l)) (r : Circuit.Randomness c h k l s) :
    outputs p gate a x r = Engine.outputs p gate a (dense p x) r := by
  simp only [outputs,Engine.outputs,Stripe.generate_eq,residuals_get,groups_get,wordFreeze_eq]

/-- The final commitment contains only the quotient and blinding columns. -/
def commitBoard (v : Outputs c h s) : Board c h (s*2+1) :=
  pack (outputsBoard (Vector.ofFn Fin.elim0 : Storage c h 0) v) (symbol v.blind)

theorem commitBoard_eq (x : Storage c h k) (v : Outputs c h s) :
    commitBoard v = pack (outputsBoard x v) (symbol v.blind) := by
  funext j
  simp only [commitBoard,pack]
  split
  · cases decide (j.val%2 = 1) <;> rfl
  · rfl

end Uxn.ZK.Proof.Universal.Streaming

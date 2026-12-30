import ZKVM.Proof.Universal.Evaluation
import ZKVM.Proof.Universal.Stripe

/-! All residuals in a group are folded with one challenge. Keep it
and the Horner accumulator in registers throughout each row. -/
namespace Uxn.ZK.Proof.Universal.Geometry
open Proximity.Binary Packed.Word

variable {c h k s : Nat} {slots : Fin s → Row h}
variable (g : Air (grid c slots) (Fin k)) (z : Scalar c h)

@[noinline] private def evaluate (plan : Evaluation z) (a : Fin s) (p : Scalar c h)
    (x y : Vector (Scalar c h) k) :=
  plan.run (g.run a p (fun j => x[j.val]) (fun j => y[j.val]))

/-- Only the zero translation evaluates all local CPU constraints.
Partition it by row so all three workers share that work. -/
private def fillRows {K : Type} (d : Nat) (f : Fin (2^d) → K) :=
  let output := Stripe.generate f
  Coset.fill (d := d) output.get

private theorem fillRows_eq {K : Type} (d : Nat) (f : Fin (2^d) → K) :
    fillRows d f = Coset.fill (d := d) f := by
  simp only [fillRows,Stripe.generate_eq]
  apply congrArg
  funext i
  exact Vector.getElem_ofFn ..

private def preparedGroup (w : Coset.Sample c h k) (a : Fin s) : Cells c h :=
  let plan := Evaluation.prepare z
  let mask := Adjacent.index (slots a)
  fillRows h fun i =>
    let j := Coset.shift mask i
    evaluate g z plan a w.points[i.val] w.rows[i.val] w.rows[j.val] * w.den

open private score from ZKVM.Proof.Universal.Coset in
@[csimp] theorem evalGroup_prepared : @evalGroup = @preparedGroup := by
  funext c h k s slots g z w a
  simp only [evalGroup,preparedGroup,fillRows_eq,score,evaluate,Evaluation.correct]
  rfl

end Uxn.ZK.Proof.Universal.Geometry

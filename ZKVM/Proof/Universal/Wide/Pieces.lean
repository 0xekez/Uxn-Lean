import ZKVM.Proof.Universal.Pieces
import ZKVM.Proof.Universal.Wide.Transform

/-! Use the same field-specific transform for quotient pieces as for
the original columns. Retain the three existing coset jobs and their
order, including sharing the transformed low piece. -/
namespace Uxn.ZK.Proof.Universal.Engine
open Geometry Circuit Proximity
open Uxn.ZK.Proof.Additive (label unit)
open private extract from ZKVM.Proof.Universal.Pieces

private def wordPieces {c h : Nat}
    (left right : Transform.Mix (Scalar c h) (Constraint.dim 0 (h+1)))
    (q : DataAt c h) (mask : Cells c h) : Buffer c h × Buffer c h :=
  let t := label c 0 (h+1)
  let a := Task.spawn fun _ => q (t (unit 0))
  let b := Task.spawn fun _ => q (t (unit 1))
  let low := Transform.wordFreeze left (q 0) mask
  (low,Transform.wordFreeze right (extract low a.get 0) (extract low b.get 1))

@[csimp] theorem wordPieces_eq : @fastPieces = @wordPieces := by
  funext c h left right q mask
  simp only [wordPieces,fastPieces,Transform.wordFreeze_eq]

end Uxn.ZK.Proof.Universal.Engine

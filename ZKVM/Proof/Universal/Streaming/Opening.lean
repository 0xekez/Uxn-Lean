import ZKVM.Proof.Universal.Streaming.Quotient

/-! A requested point and the certified row of its polynomial evaluations. -/
namespace Uxn.ZK.Proof.Universal.Streaming
open Proximity Geometry Circuit Transform Uxn.ZK.Proof.Additive
variable {c h k : Nat}

structure Opening (p : Setup c h) (x : Coefficients c h k) where
  point : Point h
  cells : Vector (Scalar c h) k
  exactAt : ∀ j : Fin k, cells[j.val] = board (dense p x) j point

end Uxn.ZK.Proof.Universal.Streaming

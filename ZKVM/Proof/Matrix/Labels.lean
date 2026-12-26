import ZKVM.Proof.Matrix.Segments

/-! Split and join binary addresses at a fixed bit position. -/
namespace Uxn.ZK.Proof.Batch
open Proximity

variable {m d k : Nat}

def glue (h : m = d+k) : VectorBits d × VectorBits k ≃ VectorBits m :=
  h.symm ▸ Fin.appendEquiv d k

theorem glue_bits (h : m = d+k) (x : VectorBits d) (y : VectorBits k) :
    List.ofFn (glue h (x,y)) = List.ofFn x ++ List.ofFn y := by
  subst m
  exact List.ofFn_fin_append x y

theorem glue_left (h : m = d+k) (x : VectorBits d) (y : VectorBits k)
    (j : Fin d) (le : d ≤ m) : glue h (x,y) (j.castLE le) = x j := by
  subst m
  exact Fin.append_left x y j

theorem glue_right (h : m = d+k) (x : VectorBits d) (y : VectorBits k)
    (j : Fin k) (lt : d+j.val < m) : glue h (x,y) ⟨_,lt⟩ = y j := by
  subst m
  exact Fin.append_right x y j

end Uxn.ZK.Proof.Batch

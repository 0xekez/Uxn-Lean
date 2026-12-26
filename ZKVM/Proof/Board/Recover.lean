import ZKVM.Proof.Openings.Bytes

/-! Row translations stay inside a coset and act on its local index. -/
namespace Uxn.ZK.Proof.Cosets
open Uxn.ZK.Proof.Additive Proximity Columns Constraint

variable {n b h k s l : Nat}

private theorem same (i : Position b h) (x : Address b h) :
    select (xorBits i (Cube.extend _ x)) = select i := by
  funext j
  unfold select
  split
  · simp [xorBits,Cube.extend]
  · rfl

private theorem moved (i : Position b h) (x : Address b h) :
    localIndex (xorBits i (Cube.extend _ x)) = xorBits (localIndex i) x := by
  funext j
  simp [localIndex,xorBits,Cube.extend,j.isLt]

end Uxn.ZK.Proof.Cosets

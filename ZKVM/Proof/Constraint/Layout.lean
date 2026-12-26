import ZKVM.Proof.Constraint.Subcube

/-! The private rows are indexed by a subcube of the evaluation domain. -/
namespace Uxn.ZK.Proof.Constraint
open Proximity

def dim (b h : Nat) := h+b-1

abbrev Address (b h : Nat) := VectorBits (dim b h)

theorem fits (b h : Nat) : dim b h ≤ h+(b+3) := by unfold dim; omega

def subspace (n b h : Nat) : Cube (field n b (h+1)) (dim b h) :=
  (domain n b h).slice (fits b h)

end Uxn.ZK.Proof.Constraint

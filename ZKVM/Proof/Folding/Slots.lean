import ZKVM.Proof.Matrix.Cache

/-!
For every projection in the plan, the two slots are consecutive
binary addresses. Express this on lists to remove the casts in
the variable domain dimensions.
-/
namespace Uxn.ZK.Proof.Folding
open Proximity
open private Cube.smaller from ZKVM.Proof.Proximity.Domain

private theorem smaller_slot {f : Binary} {m d : Nat} (eq : m = d+1) (s : Cube f m)
    (x : VectorBits d) (b : Bool) :
    List.ofFn ((Cube.smaller eq s).slot x b) = b :: List.ofFn x := by
  subst m
  exact Batch.push b x

private theorem mpr_eq {α β : Type} (h : α = β) (x : β) : HEq (h.mpr x) x := by
  cases h
  rfl

private theorem same {A B K : Type} [Field K] {x x' : A → K} {y y' : B → K}
    {p : Projection x y} {q : Projection x' y'} (hx : x = x') (hy : y = y')
    (eq : HEq p q) (i : B) (z : Bool) : p.slot i z = q.slot i z := by
  subst x' y'
  cases eq_of_heq eq
  rfl

variable {b j h : Nat}

end Uxn.ZK.Proof.Folding

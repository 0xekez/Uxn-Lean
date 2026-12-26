import ZKVM.Proof.Columns.Circuit

/-! Each slot permutes the grid by a fixed translation in the field.
The same indexing works for a row and each of its neighbours. -/
namespace Uxn.ZK.Proof.Constraint

structure Grid (I K : Type) [Field K] (s : Nat) where
  points : I → K
  injective : Function.Injective points
  slot : Fin s → Equiv.Perm I
  offset : Fin s → K
  shift : ∀ a i, points (slot a i) = points i + offset a

end Uxn.ZK.Proof.Constraint

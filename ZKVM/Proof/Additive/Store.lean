import ZKVM.Proof.Additive.Pieces

/-!
Cache one table per coset and column before handing the result to
the commitment prover. Access to a field element follows a single
path through the cached binary trees.
-/
namespace Uxn.ZK.Proof.Additive
open Constraint Proximity Columns Polynomial

abbrev RowTable (n b h : Nat) := Table (Base n b h) (dim b h)
abbrev Column (n b h : Nat) := Data (field n b (h+1)) (dim b h)
abbrev Cache (n b h k : Nat) := Vector (Table (RowTable n b h) 4) k

variable {n b h k : Nat}

def cache (xs : Fin k → Column n b h) : Cache n b h k :=
  Vector.ofFn fun a => Table.build fun t => xs a (label n b h t)

def board (v : Cache n b h k) : Board n b h k :=
  fun a i => (v[a.val].get (select i)).get (localIndex i)

def extendAll (v r : Fin k → RowTable n b h) : Fin k → Column n b h :=
  fun a => extend (subspace n b h) (outside n b h) 0 (v a) (r a)

theorem extendAll_correct (v r : Fin k → RowTable n b h) :
    ∃ p : Fin k → (Base n b h)[X],
      (∀ a, Encodes (subspace n b h) (extendAll v r a) (p a)) ∧
      (∀ a, Represents (subspace n b h) (outside n b h) (v a) (p a)) ∧
      ∀ a, Represents (subspace n b h) 0 (r a) (p a) := by
  choose p ok all using fun a => extension (v a) (r a) (sepA n b h)
  exact ⟨p,fun a => ⟨(ok a).1,all a⟩,fun a => (ok a).2.1,fun a => (ok a).2.2⟩

end Uxn.ZK.Proof.Additive

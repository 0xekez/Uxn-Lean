import ZKVM.Proof.View.Agree

/-!
The receipt depends only on the public commitments, the common
later layers and the paths at the requested indices. Express the
dependent indexing in Address.pick as a simple lookup of a layer.
-/
namespace Uxn.ZK.Proof.View
open Proximity Columns Protocol RO.Merkle

def Paired (P : Bits → Prop) (j : Nat) (xs ys : List Layer)
    (u v : Batch × Oracle) :=
  Agree P u.2 v.2 ∧ u.1.final = v.1.final ∧
    ∃ ls : List Layer, ls.length = j ∧ u.1.layers = ls ++ xs ∧ v.1.layers = ls ++ ys

private def packet (q : Address) (l : Layer) : Packet :=
  let i := resize l.height q.index
  ⟨⟨q.position,l.height,l.id,i⟩,l.tree.path i⟩

private theorem pick_eq (q : Address) (ls : List Layer) :
    (q.pick ls).map Pick.packet = ls[q.position]?.map (packet q) := by
  rw [Address.pick]
  split
  · next h => rw [List.getElem?_eq_getElem h]; rfl
  · next h => rw [List.getElem?_eq_none (Nat.le_of_not_gt h)]; rfl

end Uxn.ZK.Proof.View

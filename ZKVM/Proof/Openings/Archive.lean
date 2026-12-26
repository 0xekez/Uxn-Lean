import ZKVM.Proof.Openings.Series

/-! Reopen any layer in a stored batch by its public position. -/
namespace Uxn.ZK.Proof.Openings
open Compute Uxn.ZK.Proof.Stream Protocol Traversal

structure Archive {I : Type} (e : Source I) (n : I → Nat) (g : I → Oracle)
    (ls : I → List Layer) : Prop where
  width : Counter e n
  count : Counter e (fun i => (ls i).length)
  items : Stream.Produces e (fun i => pack (ls i) Rounds.item)
  limits : ∃ k, Poly e.scale k ∧ ∀ i, ∀ l ∈ ls i,
    l.id ≤ k i ∧ l.height ≤ k i ∧ ∀ x, (leavesOf l x).length ≤ k i
  stable : ∀ i, ∀ l ∈ ls i, Rebuild (n i) (g i) l

variable {I J : Type} {e : Source I} {a : Source J} {n : I → Nat} {g : I → Oracle}
  {ls : I → List Layer}

theorem Archive.pull (b : Archive e n g ls) {f : J → I} (l : Link e a f) :
    Archive a (fun j => n (f j)) (fun j => g (f j)) (fun j => ls (f j)) := by
  refine ⟨b.width.pull l,b.count.pull l,b.items.pull l,?_,fun j => b.stable (f j)⟩
  obtain ⟨_,p,le⟩ := b.limits
  exact ⟨_,p.comp f l.scale,fun j => le (f j)⟩

theorem Archive.select (b : Archive e n g ls) (j : (i : I) → Fin (ls i).length)
    (idx : Counter e (fun i => (j i).val)) :
    Counter e (fun i => (ls i)[j i].id) ∧
    Batch.Table e (fun i => leavesOf (ls i)[j i]) := by
  have data := b.items.get j idx
  obtain ⟨_,p,le⟩ := b.limits
  have bounds := fun i => le i _ (List.get_mem (ls i) (j i))
  exact ⟨⟨p.mono (fun i => (bounds i).1),data.first⟩,
    ⟨p.mono (fun i => (bounds i).2.1),data.second.first⟩,
    ⟨_,p,fun i => (bounds i).2.2⟩,data.second.second⟩

end Uxn.ZK.Proof.Openings

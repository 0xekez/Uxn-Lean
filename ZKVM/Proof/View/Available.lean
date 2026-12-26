import ZKVM.Proof.View.Tree

/-!
Fresh salts distinguish the leaf queries. For a branch, the
left child's digest suffices to distinguish its query from all
other branches in the traversal.
-/
namespace Uxn.ZK.Proof.View
open RO Merkle

variable {n id h p : Nat} {row : Index h → Bits} {d : Nat → Bits} {t : History}

structure Available (n id : Nat) (d : Nat → Bits) (p : Nat) (row : Index h → Bits)
    (t : History) : Prop where
  rows : Function.Injective row
  leaves : ∀ i, Merkle.frame n id (.leaf (row i)) ∉ frames t
  tags : Set.InjOn d (Set.Ico p (p + nodeCount h))
  branches : ∀ j, p ≤ j → j < p + nodeCount h → ∀ v, Merkle.frame n id (.branch (d j) v) ∉ frames t

theorem noLeaf {v : Bits} (outside : ∀ i, row i ≠ v) :
    Merkle.frame n id (.leaf v) ∉ frames (records n id d h p (some ∘ row)) := by
  intro hit
  rcases recorded_at hit with ⟨i,z,eq,same⟩|⟨j,_,_,w,same⟩
  · exact outside i ((Option.some.inj eq).trans (Node.leaf.inj (frame_inj same).2.2).symm)
  · cases (frame_inj same).2.2

theorem noBranch {u v : Bits} (outside : ∀ j, p ≤ j → j < last p h → d j ≠ u) :
    Merkle.frame n id (.branch u v) ∉ frames (records n id d h p (some ∘ row)) := by
  intro hit
  rcases recorded_at hit with ⟨i,z,eq,same⟩|⟨j,lo,hi,w,same⟩
  · cases (frame_inj same).2.2
  · exact outside j lo hi (Node.branch.inj (frame_inj same).2.2).1.symm

theorem absent {s : Bits} {a b : History} (x : s ∉ frames a) (y : s ∉ frames b) :
    s ∉ frames (a ++ b) := by
  rw [frames,List.map_append]
  exact fun hit => (List.mem_append.mp hit).elim x y

namespace Available
variable {w : Index (h+1) → Bits} (ok : Available n id d p w t)
include ok

private theorem side (b : Bool) : Function.Injective (subtree w b) := by
  intro i j eq
  have e : (Fin.cons b i : Index (h+1)) = Fin.cons b j := ok.rows eq
  funext k
  simpa using congrFun e k.succ

theorem left : Available n id d p (subtree w false) t := by
  have bound : p + nodeCount h ≤ p + nodeCount (h+1) := by simp only [nodeCount]; omega
  refine ⟨ok.side _,fun _ => ok.leaves _,ok.tags.mono (Set.Ico_subset_Ico le_rfl bound),?_⟩
  exact fun j lo hi => ok.branches j lo (hi.trans_le bound)

theorem right : Available n id d (p+nodeCount h) (subtree w true)
    (records n id d h p (some ∘ subtree w false) ++ t) := by
  have bound : p + nodeCount h + nodeCount h ≤ p + nodeCount (h+1) := by
    simp only [nodeCount]
    omega
  have start : p ≤ p + nodeCount h := Nat.le_add_right _ _
  refine ⟨ok.side _,?_,ok.tags.mono (Set.Ico_subset_Ico start bound),?_⟩
  · intro i
    refine absent (noLeaf ?_) (ok.leaves _)
    intro j eq
    have ne : (Fin.cons false j : Index (h+1)) = Fin.cons true i := ok.rows eq
    simpa using congrFun ne 0
  · intro j lo hi v
    refine absent (noBranch ?_) (ok.branches j (start.trans lo) (hi.trans_le bound) v)
    intro k low high eq
    have := last_le p h
    have same := ok.tags (x₁ := k) (x₂ := j) ⟨low,by omega⟩ ⟨by omega,by omega⟩ eq
    omega

theorem parent (v : Bits) :
    Merkle.frame n id (.branch (d (last p h)) v) ∉ frames
      (records n id d h (p+nodeCount h) (some ∘ subtree w true) ++
        (records n id d h p (some ∘ subtree w false) ++ t)) := by
  have a := last_le p h
  have b := last_le (p+nodeCount h) h
  have bound : p + nodeCount h + nodeCount h ≤ p + nodeCount (h+1) := by
    simp only [nodeCount]
    omega
  have loc : last p h ∈ Set.Ico p (p+nodeCount (h+1)) := ⟨a.1,by omega⟩
  refine absent (noBranch ?_) (absent (noBranch ?_) (ok.branches _ loc.1 loc.2 v)) <;>
    intro j lo hi eq <;>
    have same := ok.tags (x₁ := j) ⟨by omega,by omega⟩ loc eq <;> omega

end Available
end Uxn.ZK.Proof.View

import ZKVM.Proof.View.Fresh

/-!
A proof-side description of the first tree. Number nodes in the
postorder used by Merkle.build. Assign one disjoint tape block
per node. The tree shape, root and all sibling digests are now
independent of the leaf data. Only the data at the chosen index
can change its path.
-/
namespace Uxn.ZK.Proof.View
open RO Merkle

def tag (n : Nat) (r : Coins) (j : Nat) := chunk n (skip (j*n) r)

def last (p h : Nat) := p + nodeCount h - 1

theorem count_pos (h : Nat) : 0 < nodeCount h := by
  cases h <;> simp only [nodeCount] <;> omega

theorem last_le (p h : Nat) : p ≤ last p h ∧ last p h < p + nodeCount h := by
  have := count_pos h
  unfold last
  omega

theorem last_next (p h : Nat) : last p (h+1) = p + nodeCount h + nodeCount h := by
  rw [last,nodeCount]
  omega

variable (n id : Nat) (d : Nat → Bits)

def tree : (h p : Nat) → (Index h → Bits) → Tree h
  | 0, p, row => ⟨d p,fun _ => .leaf (row Fin.elim0)⟩
  | h+1, p, row =>
    parent (tree h p (subtree row false))
      (tree h (p+nodeCount h) (subtree row true)) (d (last p (h+1)))

theorem root (h p : Nat) (row : Index h → Bits) : (tree d h p row).root = d (last p h) := by
  cases h <;> rfl

theorem path_eq {h : Nat} {row other : Index h → Bits} (p : Nat) (i : Index h)
    (eq : row i = other i) :
    (tree d h p row).path i = (tree d h p other).path i := by
  induction h generalizing p with
  | zero =>
    have e : Fin.elim0 (α := Bool) = i := Subsingleton.elim _ _
    rw [tree,tree]
    simp only [e,eq]
  | succ h ih =>
    let j := fun k : Fin h => i k.succ
    have back : Fin.cons (α := fun _ => Bool) (i 0) j = i := by
      funext k
      cases k using Fin.cases <;> simp [j]
    have same (p) := ih (row := subtree row (i 0)) (other := subtree other (i 0)) p j
      (by rw [subtree,subtree,back,eq])
    rw [tree,tree]
    simp only [parent,root]
    cases side : i 0 <;> simp only [side,Bool.false_eq_true,if_false,if_true] at same ⊢
    · exact congrArg (fun a => Path.next a _) (same p)
    · exact congrArg (fun a => Path.next a _) (same (p+nodeCount h))

/-- A leaf can be kept out of the table used by a later observer.
Internal nodes are always included. -/
def records : (h p : Nat) → (Index h → Option Bits) → History
  | 0, p, row =>
    match row Fin.elim0 with
    | none => []
    | some v => store (Merkle.frame n id (.leaf v)) 0 (d p)
  | h+1, p, row =>
    let q := p + nodeCount h
    let f := Merkle.frame n id (.branch (d (last p h)) (d (last q h)))
    store f 0 (d (last p (h+1))) ++
      (records h q (fun i => row (Fin.cons true i)) ++ records h p (fun i => row (Fin.cons false i)))

variable {n id d}

theorem recorded_at {h p : Nat} {row : Index h → Option Bits} {s : Bits}
    (hit : s ∈ frames (records n id d h p row)) :
    (∃ i v, row i = some v ∧ s = Merkle.frame n id (.leaf v)) ∨
    (∃ j, p ≤ j ∧ j < last p h ∧ ∃ v, s = Merkle.frame n id (.branch (d j) v)) := by
  induction h generalizing p with
  | zero =>
    rw [records] at hit
    split at hit
    · contradiction
    · next v eq => exact .inl ⟨_,v,eq,frames_store hit⟩
  | succ h ih =>
    rw [records] at hit
    simp only [frames,List.map_append,List.mem_append] at hit
    rw [last_next]
    have a := last_le p h
    have b := last_le (p+nodeCount h) h
    rcases hit with head|right|left
    · exact .inr ⟨_,a.1,by omega,_,frames_store head⟩
    · rcases ih right with ⟨i,v,eq,e⟩|⟨j,lo,hi,e⟩
      · exact .inl ⟨Fin.cons true i,v,eq,e⟩
      · exact .inr ⟨j,by omega,by omega,e⟩
    · rcases ih left with ⟨i,v,eq,e⟩|⟨j,lo,hi,e⟩
      · exact .inl ⟨Fin.cons false i,v,eq,e⟩
      · exact .inr ⟨j,lo,by omega,e⟩

end Uxn.ZK.Proof.View

import ZKVM.Proof.RO.OracleTree

/-! Honest openings replay under any extension of the builder's
final oracle. No probabilistic premise is needed, including for a
constant tape or a table that already answered some of the keys. -/
namespace Uxn.ZK.Proof.RO.Merkle
variable {h n id : Nat} {a b : Oracle}

def Replays (t : Tree h) (n id : Nat) (b : Oracle) :=
  ∀ i, walk n id i (t.path i) b = (t.root,b)

private theorem parent_replays {l r : Tree h} {root : Bits}
    (left : Replays l n id b) (right : Replays r n id b)
    (top : hash n id (.branch l.root r.root) b = (root,b)) :
    Replays (parent l r root) n id b := by
  intro i
  let j := fun k => i (Fin.succ k)
  simp only [parent]
  cases side : i 0
  · change hash n id (join (i 0) (walk n id j (l.path j) b).1 r.root)
      (walk n id j (l.path j) b).2 = _
    rw [side,left j]
    exact top
  · change hash n id (join (i 0) (walk n id j (r.path j) b).1 l.root)
      (walk n id j (r.path j) b).2 = _
    rw [side,right j]
    exact top

private theorem hash_stable (n id : Nat) (node : Node) : Stable (hash n id node) :=
  (Block.digest_reads _ _).stable

theorem build_replays (rows : Index h → Bits) (ext : Extends (build n id h rows a).2 b) :
    Replays (build n id h rows a).1 n id b := by
  induction h generalizing a with
  | zero =>
    intro i
    exact (hash_stable n id (.leaf (rows Fin.elim0)) a).2 b ext
  | succ h ih =>
    let l := build n id h (subtree rows false) a
    let r := build n id h (subtree rows true) l.2
    have top := hash_stable n id (.branch l.1.root r.1.root) r.2
    have afterR : Extends r.2 b := top.1.trans ext
    have afterL : Extends l.2 b :=
      (((build_reads n id h (subtree rows true)).stable l.2).1).trans afterR
    exact parent_replays (ih (a := a) _ afterL) (ih (a := l.2) _ afterR) (top.2 b ext)

theorem build_open (n id h : Nat) (rows : Index h → Bits) (a : Oracle) (i : Index h) :
    let (tree,b) := build n id h rows a
    (tree.path i).data = rows i ∧ walk n id i (tree.path i) b = (tree.root,b) :=
  ⟨build_data n id h rows a i, build_replays (n := n) (id := id) (a := a) rows (.refl _) i⟩

end Uxn.ZK.Proof.RO.Merkle

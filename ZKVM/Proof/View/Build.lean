import ZKVM.Proof.View.Available

/-!
For every oracle satisfying the freshness conditions the postorder
description agrees with the executable builder, including the exact
order of entries and the number of tape bits consumed.
-/
namespace Uxn.ZK.Proof.View
open RO Merkle

variable {n id h p : Nat} {r : Coins} {t : History} {row : Index h → Bits}

def cursor (n p : Nat) (r : Coins) (t : History) : Oracle := ⟨skip (p*n) r,t⟩

private theorem node {a : Node} (fresh : Merkle.frame n id a ∉ frames t) (p : Nat) (r : Coins) :
    Merkle.hash n id a (cursor n p r t) =
      (tag n r p,cursor n (p+1) r (store (Merkle.frame n id a) 0 (tag n r p) ++ t)) := by
  rw [Merkle.hash,digest (g := cursor n p r t) fresh]
  simp only [cursor,tag,skip_skip,Nat.succ_mul]

theorem build_at (ok : Available n id (tag n r) p row t) :
    build n id h row (cursor n p r t) =
      (tree (tag n r) h p row,cursor n (p+nodeCount h) r
        (records n id (tag n r) h p (some ∘ row) ++ t)) := by
  induction h generalizing p t with
  | zero =>
    rw [build]
    simp only [bind,StateT.bind,pure,StateT.pure,node (ok.leaves Fin.elim0)]
    rfl
  | succ h ih =>
    have join := node (ok.parent (tag n r (last (p+nodeCount h) h)))
      (p+nodeCount h+nodeCount h) r
    rw [build]
    simp only [bind,StateT.bind,pure,StateT.pure,ih ok.left,ih ok.right,root,join]
    rw [tree,records]
    simp only [nodeCount]
    simp only [Function.comp_def,last_next,List.append_assoc,Nat.add_assoc,subtree]

theorem build_eq (g : Oracle) (ok : Available n id (tag n g.tape) 0 row g.table) :
    build n id h row g =
      (tree (tag n g.tape) h 0 row,⟨skip (nodeCount h*n) g.tape,
        records n id (tag n g.tape) h 0 (some ∘ row) ++ g.table⟩) := by
  have start : cursor n 0 g.tape g.table = g := by
    have z : skip 0 g.tape = g.tape := by funext i; simp [skip]
    simp [cursor,z]
  have eq := build_at ok
  rw [start,Nat.zero_add] at eq
  exact eq

theorem no_request {label : Protocol.Commit} {ms : Protocol.Prefix} {l : Nat}
    {d : Nat → Bits} {row : Index h → Option Bits} :
    Protocol.frame l label ms ∉ frames (records n id d h p row) := by
  intro hit
  rcases recorded_at hit with ⟨_,_,_,same⟩ | ⟨_,_,_,_,same⟩ <;>
    exact Protocol.separated _ _ _ _ _ _ same

end Uxn.ZK.Proof.View

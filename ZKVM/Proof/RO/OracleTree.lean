import ZKVM.Proof.RO.OraclePath

/-! Commit a complete binary tree using n-bit oracle replies. A path
is recovered from the stored sibling digests without another oracle call.
The data supplied by a caller can include the private leaf salt. -/
namespace Uxn.ZK.Proof.RO.Merkle

structure Tree (h : Nat) where
  root : Bits
  path : Index h → Path h

variable {h : Nat}

def subtree (rows : Index (h+1) → Bits) (right : Bool) (i : Index h) :=
  rows (Fin.cons right i)

def parent (a b : Tree h) (d : Bits) : Tree (h+1) where
  root := d
  path i :=
    let j := fun k => i (Fin.succ k)
    if i 0 then .next (b.path j) a.root else .next (a.path j) b.root

def build (n id : Nat) : (h : Nat) → (Index h → Bits) → Read (Tree h)
  | 0, rows => do
    let row := rows Fin.elim0
    return ⟨← hash n id (.leaf row),fun _ => .leaf row⟩
  | h+1, rows => do
    let a ← build n id h (subtree rows false)
    let b ← build n id h (subtree rows true)
    return parent a b (← hash n id (.branch a.root b.root))

def nodeCount : Nat → Nat
  | 0 => 1
  | h+1 => nodeCount h + (nodeCount h + 1)

theorem count_eq (h : Nat) : nodeCount h + 1 = 2^(h+1) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [nodeCount,Nat.pow_succ,← ih]; omega

theorem build_reads (n id h : Nat) (rows : Index h → Bits) :
    Reads (nodeCount h * n) (build n id h rows) := by
  induction h with
  | zero =>
    rw [nodeCount,Nat.one_mul,build]
    exact (Block.digest_reads _ _).bind fun _ => .result _ 0
  | succ h ih =>
    rw [nodeCount,Nat.add_mul,Nat.add_mul,Nat.one_mul,build]
    exact (ih _).bind fun _ => (ih _).bind fun _ =>
      (Block.digest_reads _ _).bind fun _ => .result _ 0

private theorem route (rows : Index (h+1) → Bits) (i : Index (h+1)) :
    subtree rows (i 0) (fun j => i j.succ) = rows i := by
  unfold subtree
  apply congrArg rows
  funext k
  cases k using Fin.cases <;> simp

theorem build_data (n id h : Nat) (rows : Index h → Bits) (a : Oracle) (i : Index h) :
    ((build n id h rows a).1.path i).data = rows i := by
  induction h generalizing a with
  | zero =>
    change rows Fin.elim0 = _
    exact congrArg rows (funext fun j => Fin.elim0 j)
  | succ h ih =>
    let l := build n id h (subtree rows false) a
    let r := build n id h (subtree rows true) l.2
    let j := fun k => i (Fin.succ k)
    rw [← route rows i,build]
    change (if i 0 then Path.next (r.1.path j) l.1.root
      else Path.next (l.1.path j) r.1.root).data = _
    cases side : i 0
    · exact ih _ a j
    · exact ih _ l.2 j

end Uxn.ZK.Proof.RO.Merkle

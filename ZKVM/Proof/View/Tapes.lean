import ZKVM.Proof.View.Couple

/-! Replace oracle answers outside the subtree being reconstructed. -/
namespace Uxn.ZK.Proof.View
open RO Merkle Proximity

variable {n b h k s l : Nat}

private theorem replace {d e : Nat → Bits} (j p : Nat)
    (same : ∀ i, p ≤ i → i < p + nodeCount j → d i = e i)
    (u : Index j → Bits) (v : Index j → Option Bits) (n id : Nat) :
    tree d j p u = tree e j p u ∧ records n id d j p v = records n id e j p v := by
  induction j generalizing p with
  | zero =>
    have eq := same p le_rfl (by rw [nodeCount]; omega)
    simp only [tree,records,eq,and_self]
  | succ j ih =>
    let q := p+nodeCount j
    have span : p+nodeCount (j+1) = q+nodeCount j+1 := by unfold q; simp [nodeCount,Nat.add_assoc]
    have left := ih p (fun i a b => same i a (by rw [span]; unfold q; omega))
      (subtree u false) (fun i => v (Fin.cons false i))
    have right := ih q (fun i a b => same i (by unfold q at a; omega) (by omega))
      (subtree u true) (fun i => v (Fin.cons true i))
    have a := last_le p j
    have c := last_le q j
    have top := last_le p (j+1)
    have rel : p ≤ q := Nat.le_add_right _ _
    have eq := same (last p (j+1)) top.1 top.2
    have first := same (last p j) a.1 (by rw [span]; unfold q; omega)
    have second := same (last q j) (rel.trans c.1) (by omega)
    constructor
    · rw [tree,tree,left.1,right.1,eq]
    · rw [records,records,left.2,right.2,eq,first,second]

end Uxn.ZK.Proof.View

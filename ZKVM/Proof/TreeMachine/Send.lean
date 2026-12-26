import ZKVM.Proof.TreeMachine.Open

/-! From the tree pass to a complete commit and challenge round. -/
namespace Uxn.ZK.Proof.Traversal
open Compiler Uxn.ZK.Proof.Stream RO Protocol

theorem sent (n : Nat) (g : Oracle) (ls : List Layer) (d : Draft) :
    let out := send n ls d g
    Extends g out.2 ∧ Rebuild n out.2 out.1 ∧ leavesOf out.1 = d.rows := by
  let tree := Merkle.build (3*n) d.id d.height d.rows g
  let c : Commit := ⟨d.data,tree.1.root,d.extra⟩
  have ext := ((request_reads n c (ls.map Layer.message)).stable tree.2).1
  exact ⟨(((Merkle.build_reads _ _ _ _).stable g).1.trans ext),
    rebuild (n := n) (v := d.rows) (g := g) d.data d.extra _ ext,
    funext (send_data n g ls d)⟩

theorem program_extends (g : Oracle) (s data : Bits) : Extends g (Hiding.program s data g).2 := by
  have saved (o : Oracle) (key : Bits) (b : Bool) : Extends o (o.answer key (some b)).2 := by
    intro k z hit
    unfold Oracle.answer
    cases hk : o.table.lookup key with
    | some => exact hit
    | none =>
      have diff : k ≠ key := by rintro rfl; simp [hit] at hk
      simp [List.lookup,beq_eq_false_iff_ne.mpr diff,hit]
  unfold Hiding.program
  generalize data.zipIdx = xs
  induction xs generalizing g with
  | nil => exact Extends.refl _
  | cons x xs ih => exact (saved _ (RO.key s x.2) x.1).trans (ih _)

variable {I : Type} {e : Source I} {n : I → Nat} {ls : I → List Layer} {d : I → Draft}

theorem round (mode : Cost.Access) (g : I → Oracle) (width : Counter e n)
    (label : Counter e (fun i => (d i).id)) (rows : Batch.Table e (fun i => (d i).rows))
    (data : Stream.Produces e (fun i => (d i).data)) (extra : Counter e (fun i => (d i).extra))
    (past : Stream.Produces e (fun i => history ((ls i).map Layer.message))) :
    Calls e mode g (fun i =>
      let l := (send (n i) (ls i) (d i) (g i)).1
      pair l.tree.root l.reply) (fun i => (send (n i) (ls i) (d i) (g i)).2) := by
  refine (root mode g ((Counter.const e 3).mul width) label rows).bind ?_
  intro J a f link digest
  let c := fun i => (send (n i) (ls i) (d i) (g i)).1.commit
  have p : Written a (fun j => c (f j)) := ⟨data.pull link,digest,extra.pull link⟩
  have request := Calls.request (ms := fun j => (ls (f j)).map Layer.message) mode
    (fun j => (Merkle.build (3*n (f j)) (d (f j)).id (d (f j)).height
      (d (f j)).rows (g (f j))).2) (width.pull link) p (past.pull link)
  exact request.map fun _ l reply => (digest.pull l).pair reply

end Uxn.ZK.Proof.Traversal

import ZKVM.Proof.Seed.Cached

/-! The resident prover retains the transformed columns for one circuit.
It shares the transform plan across both witness matrices and reduces
the committed columns to one cached FRI word. -/
namespace Uxn.ZK.Proof.Seed.Resident
open Universal Geometry Circuit Protocol
open Uxn.ZK.Proof.Additive (board)
variable (H : Blocks) {n c h k l s : Nat}

open Uxn.ZK.Proof.Additive (Table select localIndex)
open Proximity (VectorBits)

/-- Compute the two address paths once for a whole row. -/
private def fetch {α : Type} : {d : Nat} → Table α d → Bits → α
  | 0, .one a, _ => a
  | _+1, .pair l r, bs => fetch (if bs.head?.getD false then r else l) bs.tail

private theorem fetch_eq {α : Type} {d : Nat} (t : Table α d) (i : VectorBits d) :
    fetch t (List.ofFn i) = t.get i := by
  induction d with
  | zero => cases t; rfl
  | succ d ih =>
    cases t with
    | pair l r =>
      rw [List.ofFn_succ,fetch,Table.get]
      exact ih _ (Fin.tail (α := fun _ => Bool) i)

private def publish (id extra : Nat) (label : Bits) (x : Storage c h k)
    (salt : Point h → Bits) : Draft :=
  ⟨h+4,id,fun i =>
    let coset := List.ofFn (select i)
    let row := List.ofFn (localIndex i)
    Columns.encodeRow (FieldAt c h)
      (fun j : Fin k => fetch (fetch x[j.val] coset) row) (salt i),label,extra⟩

private theorem publish_eq (id extra : Nat) (label : Bits) (x : Storage c h k)
    (salt : Point h → Bits) :
    publish id extra label x salt = draft id extra label (board x) salt := by
  simp only [publish,fetch_eq]
  refine congrArg (fun rows => Draft.mk (h+4) id rows label extra) ?_
  funext i
  apply congrArg (fun v : Fin k → Scalar c h => Columns.encodeRow (FieldAt c h) v (salt i))
  funext j
  exact fetch_eq _ _

def commitAll (v : Circuit n c h k l s) (label : Bits) (t : Witness c h k l)
    (r : Randomness c h k l s) : Codec.Bundle :=
  let p := Engine.plan c h
  let x := Engine.encode p t.before r.base
  let b := send H n [] (publish 0 (scalarExtra n c h) label x (r.salt 0))
  let u := (FieldAt c h).read b.reply
  let y := Engine.withAfter t.after u (fun aux => Engine.encode p aux r.aux)
  let a := send H n [b] (publish 1 (scalarExtra n c h) [] y (r.salt 1))
  let cells := together x y
  let out := Engine.outputs p (v.gates u) ((FieldAt c h).read a.reply) cells r
  let all := pack (outputsBoard cells out) (symbol out.blind)
  let q := send H n [a,b] (draft 2 (mixExtra n c h (k+l) s) [] all (r.salt 2))
  bundle H v.plan [q,a,b] (compressedTree cells out q.reply).get

private theorem commit (older : List Layer) (d : Draft) (next : Layer → RO.Read Transcript)
    {z : Transcript} (rest : Resolves H.bit (next (send H n older d)) z) :
    Resolves H.bit (commitThen n older d next) z :=
  (resolve_send H n older d).bind (f := next) rest

theorem resolve_commitAll (v : Circuit n c h k l s) (label : Bits) (t : Witness c h k l)
    (r : Randomness c h k l s) :
    Resolves H.bit (v.prove label t r) (commitAll H v label t r).expand := by
  simp only [commitAll,publish_eq,Engine.withAfter,Engine.encode_eq,Engine.outputs_eq,compressedTree_eq,
    Circuit.prove_fast,fast,fastStage,transmitFast]
  apply commit H
  apply commit H
  apply commit H
  exact resolve_bundle H v.plan _ _

end Uxn.ZK.Proof.Seed.Resident

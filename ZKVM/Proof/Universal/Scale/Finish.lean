import ZKVM.Proof.Universal.Scale.Prove
import ZKVM.Proof.Universal.Scale.Gather

/-! Select the requested paths after the final challenge. The codec
forces each path independently and never retains a list of open rows. -/
namespace Uxn.ZK.Proof.Universal.Scale
open RO Protocol Proximity Geometry Circuit Transform Streaming Uxn.ZK.Proof.Additive
variable {S : Type} (db : Store S) {n c h k l s : Nat}


private def packet {ls : List Layer} (p : Pick ls) : Codec.Pkt :=
  let l := ls[p.position]
  ⟨⟨p.position.val,l.height,l.id,p.index⟩,fun _ => l.tree.path p.index⟩

def close (ls : List Layer) (ps : List (Pick ls)) : Codec.Bundle :=
  ⟨ls.map Layer.commit,ps.map packet⟩

theorem close_eq (ls : List Layer) (ps : List (Pick ls)) :
    (close ls ps).expand = Protocol.finish ls ps := by
  simp only [close,Codec.Bundle.expand,Protocol.finish,List.map_map]
  rfl

variable (p : Setup c h) (x : Coefficients c h k)
  (b : Streaming.Commitment (h+4)) (salt : Point h → Bits) (tag : Bits) (extra : Nat)

def finish (a : Fri.Plan (FieldAt c h) n 3 (h+1)) (z : Proximity.Batch) (g : S)
    (ok : StableAt p x b salt n (db.oracle g)) : Codec.Bundle × S :=
  let qs := a.requests z.messages z.final.reply
  let rows := WideColumn.openings p x qs z.layers.length
  let result := restore p x b salt tag extra z rows
  (close result.all (qs.filterMap (Address.pick result.all)),
    db.refresh g (rows.map (stamp p x b salt n (db.oracle g) ok)))

theorem finish_eq (a : Fri.Plan (FieldAt c h) n 3 (h+1)) (z : Proximity.Batch) (g : S)
    (ok : StableAt p x b salt n (db.oracle g))
    (last : z.layers.dropLast ++ [base p x b salt tag extra] = z.layers) :
    let r := finish db p x b salt tag extra a z g ok
    (r.1.expand,db.oracle r.2) = (a.transcript z,db.oracle g) := by
  simp only [finish,db.refresh_eq,close_eq,Fri.Plan.transcript]
  rw [restore_eq p x b salt tag extra z _ last]

variable (v : Circuit n c h k l s) (r : Circuit.Randomness c h k l s)

theorem tail (layer : Layer) (after : Scalar c h → PrivateRows c h l) (u : S) :
    let z := later db v r p x layer after u
    z.1.layers.dropLast ++ [layer] = z.1.layers ∧ Extends (db.oracle u) (db.oracle z.2) := by
  let g := Journal.start (db.oracle u)
  have h := later_tail v r p x layer after g
  obtain ⟨e,t⟩ := Prod.mk.inj (later_agree db v r p x layer after u g rfl)
  dsimp only
  rw [e,t]
  exact ⟨h.last,h.extendsOracle⟩

def complete (after : Scalar c h → PrivateRows c h l) (u : S)
    (ok : StableAt p x b (r.salt 0) n (db.oracle u)) :=
  let e := scalarExtra n c h
  let layer := base p x b (r.salt 0) tag e
  let z := later db v r p x layer after u
  finish db p x b (r.salt 0) tag e v.plan z.1 z.2
    (fun o more i => ok o ((tail db p x v r layer after u).2.trans more) i)

def runFrom (after : Scalar c h → PrivateRows c h l) (u : S) :=
  let stage := initial db p x (r.salt 0) n (scalarExtra n c h) tag u
  complete db p x stage.1 tag v r after stage.2
    (stable db p x (r.salt 0) n (scalarExtra n c h) tag u)

def run (t : Witness c h k l) : StateM S Codec.Bundle :=
  let plan := Engine.plan c h
  let x := coefficients plan t.before r.base
  runFrom db plan x tag v r t.after

end Uxn.ZK.Proof.Universal.Scale

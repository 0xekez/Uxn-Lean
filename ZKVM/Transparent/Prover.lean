import ZKVM.Transparent.Slices
import ZKVM.Transparent.Panels

/-! The private trace is transformed once. A pair of coefficient columns
replaces sixteen complete translates. The mask buffer for the base columns
can be freed before the openings are known. No cache of oracle keys is used. -/
namespace Uxn.ZK.Transparent.Compact
open Proof.Universal
open Proof.Universal.Geometry
open Proof.Universal.Circuit
open Proof.Universal.Streaming (Setup coefficients dense)
open Proof.Segmented (Columns)
open Proof.Additive (board)
open Proof.Protocol (Layer)
open private Proof.Seed.Resident.publish_eq from ZKVM.Proof.Seed.Resident
open private Proof.Segmented.Prove.remaining Proof.Segmented.Prove.store
  Proof.Segmented.Prove.store_eq from ZKVM.Proof.Segmented.Prove

variable (H : Proof.Seed.Blocks) {n c h k l s : Nat} (hash : Hasher H n)
  (v : Circuit n c h k l s) (p : Setup c h) (x : Columns c h k)
  (r : Randomness c h k l s) (label : Bits)

private def last (b a : Layer) (y : Streaming.Coefficients c h l) : Proof.Proximity.Batch :=
  let f := FieldAt c h
  let cells := x.join (Columns.ofVector y)
  let out := Panels.outputs p (f.read a.reply) cells.get v (f.read b.reply) r
  let q := send H n [a,b] (draft 2 (mixExtra n c h (k+l) s) [] (Streaming.commitBoard out) (r.salt 2))
  foldLayers H n c h (h+1) le_rfl [q,a,b] (Proof.Segmented.Mix.compress p cells out q.reply).get

private theorem last_oldest (b a : Layer) (y : Streaming.Coefficients c h l) :
    let z := last H v p x r b a y
    z.layers.dropLast ++ [b] = z.layers := by
  unfold last
  exact oldest H n c h (h+1) le_rfl [_,a] b _

private def later (b : Layer) (after : Scalar c h → PrivateRows c h l) :=
  let y := Engine.withAfter after ((FieldAt c h).read b.reply) fun t => coefficients p t r.aux
  let a := send H n [b] (draft 1 (scalarExtra n c h) [] (board (Streaming.auxiliary p y)) (r.salt 1))
  last H v p x r b a y

private def finish (d : Nodes (h+4)) (after : Scalar c h → PrivateRows c h l) :=
  let b := base H n p x (r.salt 0) d label []
  restore H n p x (r.salt 0) d label v.plan (later H v p x r b after)

private theorem finish_eq (d : Nodes (h+4)) (after : Scalar c h → PrivateRows c h l) :
    finish H v p x r label d after =
      let z := later H v p x r (base H n p x (r.salt 0) d label []) after
      Scale.close z.all ((v.plan.requests z.messages z.final.reply).filterMap
        (Proof.Proximity.Address.pick z.all)) := by
  apply restore_eq
  exact last_oldest H v p x r _ _ _

private def execute (after : Scalar c h → PrivateRows c h l) :=
  finish H v p x r label (nodes H n p x (r.salt 0) hash) after

def run (t : Witness c h k l) :=
  let plan := Proof.Segmented.Plan.base c h
  execute H hash v plan (Proof.Segmented.Prove.store plan t.before r.base)
    (Proof.Segmented.Prove.remaining r) label t.after

private theorem last_eq (b a : Layer) (y : Streaming.Coefficients c h l) :
    last H v p x r b a y =
      let f := FieldAt c h
      let cells := together (dense p x.unpack) (dense p y)
      let out := Engine.outputs p (v.gates (f.read b.reply)) (f.read a.reply) cells r
      let all := pack (outputsBoard cells out) (symbol out.blind)
      let q := Proof.Seed.Resident.send H n [a,b]
        (draft 2 (mixExtra n c h (k+l) s) [] all (r.salt 2))
      Proof.Seed.Resident.emit H v.plan (h+1) le_rfl [q,a,b] (compressedTree cells out q.reply).get := by
  have same (z : Columns c h (k+l)) : Vector.ofFn z.get = z.unpack := rfl
  simp only [last,Panels.outputs_eq,Proof.Segmented.Gates.outputs_eq,same,Streaming.outputs_eq,fold_eq H n c h v,send_eq,
    Proof.Segmented.Mix.compress_eq,Streaming.compress_eq,Columns.unpack_join,Columns.unpack_ofVector,
    Streaming.dense_join,Streaming.commitBoard_eq (together (dense p x.unpack) (dense p y))]

theorem run_eq (t : Witness c h k l) :
    run H hash v r label t = Proof.Seed.Resident.commitAll H v label t r := by
  have reduce (p : Setup c h) (x : Columns c h k) :
      execute H hash v p x (Proof.Segmented.Prove.remaining r) label t.after =
      execute H hash v p x r label t.after := rfl
  rw [run,reduce,execute,finish_eq]
  unfold Proof.Seed.Resident.commitAll Proof.Seed.Resident.bundle
  apply congrArg (fun z : Proof.Proximity.Batch => Scale.close z.all
    ((v.plan.requests z.messages z.final.reply).filterMap (Proof.Proximity.Address.pick z.all)))
  erw [base_eq]
  simp only [later,Engine.withAfter,last_eq,send_eq,
    Proof.Segmented.Prove.store_eq,Proof.Segmented.Plan.base_eq,Streaming.auxiliary_eq,
    Streaming.dense_eq,Proof.Seed.Resident.publish_eq]

end Uxn.ZK.Transparent.Compact

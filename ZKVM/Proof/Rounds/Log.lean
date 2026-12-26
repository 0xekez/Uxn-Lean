import ZKVM.Proof.Rounds.Down
import ZKVM.Proof.Size.Budget

/-!
For each round retain its private leaf table, plus its public
contribution to the proof and the next Fiat–Shamir key.
-/
namespace Uxn.ZK.Proof.Rounds
open Compiler Compute Uxn.ZK.Proof.Stream Protocol Traversal

def item (l : Layer) := pair (unary l.id) (pair (unary l.height) (Batch.encode (leavesOf l)))

def commits (label : Bits) (ls : List Layer) :=
  ls.flatMap fun l => (Serial.commit label).put l.commit

def store (label : Bits) (ls : List Layer) :=
  pair (unary ls.length) (pair (pack ls item) (commits label ls))

def log (label : Bits) (ls : List Layer) :=
  pair (history (ls.map Layer.message)) (store label ls)

def result (label : Bits) (z : Proximity.Batch) := pair z.final.reply (store label z.all)

variable {I : Type} {e : Source I} {label : I → Bits} {ls : I → List Layer} {l : I → Layer}

theorem push (old : Stream.Produces e (fun i => store (label i) (ls i)))
    (table : Stream.Produces e (fun i => item (l i)))
    (header : Stream.Produces e (fun i => (Serial.commit (label i)).put (l i).commit)) :
    Stream.Produces e (fun i => store (label i) (l i::ls i)) := by
  have count : Stream.Produces e (fun i => unary (l i::ls i).length) :=
    (old.first.cons true).congr (fun _ => (unary_succ _).symm)
  exact count.pair ((table.pair old.second.first).pair (header.append old.second.second))

theorem entry (id : Counter e (fun i => (l i).id))
    (rows : Batch.Table e (fun i => leavesOf (l i))) :
    Stream.Produces e (fun i => item (l i)) :=
  id.read.pair (rows.dim.read.pair rows.data)

theorem header (p : Written e (fun i => (l i).commit))
    (field : Stream.Produces e (fun i => Serial.compact (label i) (l i).data)) :
    Stream.Produces e (fun i => (Serial.commit (label i)).put (l i).commit) :=
  (p.extra.code.append field.sized).append p.root.sized

theorem advance (old : Stream.Produces e (fun i => log (label i) (ls i)))
    (p : Written e (fun i => (l i).commit)) (reply : Stream.Produces e (fun i => (l i).reply))
    (id : Counter e (fun i => (l i).id)) (rows : Batch.Table e (fun i => leavesOf (l i)))
    (field : Stream.Produces e (fun i => Serial.compact (label i) (l i).data)) :
    Stream.Produces e (fun i => log (label i) (l i::ls i)) :=
  (p.extend reply old.first).pair (push old.second (entry id rows) (header p field))

end Uxn.ZK.Proof.Rounds

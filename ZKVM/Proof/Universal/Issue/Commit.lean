import ZKVM.Proof.Universal.Issue.Inputs

/-! Append one layer and expose its challenge. Both access modes use
the same encoding of the retained layer. Programming is used only for
the simulator's matrix weights. -/
namespace Uxn.ZK.Proof.Universal.Issue
open Compute Uxn.ZK.Proof.Stream Protocol Traversal

def record (tag : Bits) (ls : List Layer) (l : Layer) :=
  Compiler.pair l.reply (Rounds.log tag (l::ls))

variable {I : Type} {e : Source I} {u : Env I} {n : I → Nat}
    {tag : I → Bits} {ls : I → List Layer} {d : I → Draft} {l : I → Layer}

structure Prepared (e : Source I) (tag : I → Bits) (ls : I → List Layer) (d : I → Draft) : Prop where
  id : Counter e (fun i => (d i).id)
  rows : Batch.Table e (fun i => (d i).rows)
  data : Stream.Produces e (fun i => (d i).data)
  extra : Counter e (fun i => (d i).extra)
  compact : Stream.Produces e (fun i => Serial.compact (tag i) (d i).data)
  history : Stream.Produces e (fun i => Rounds.log (tag i) (ls i))

variable (p : Prepared e tag ls d)
include p

theorem Prepared.pull {J : Type} {a : Source J} {f : J → I} (link : Link e a f) :
    Prepared a (tag ∘ f) (ls ∘ f) (d ∘ f) :=
  ⟨p.id.pull link,p.rows.pull link,p.data.pull link,p.extra.pull link,
    p.compact.pull link,p.history.pull link⟩

theorem Prepared.commit (mode : Cost.Access) (g : I → Oracle) (width : Counter e n) :
    Calls e mode g (fun i => record (tag i) (ls i) (send (n i) (ls i) (d i) (g i)).1)
      (fun i => (send (n i) (ls i) (d i) (g i)).2) := by
  let out := fun i => send (n i) (ls i) (d i) (g i)
  have leaves : Batch.Table e (fun i => leavesOf (out i).1) :=
    p.rows.eq fun _ x => (send_data _ _ _ _ x).symm
  refine (Traversal.round (ls := ls) (d := d) mode g width p.id p.rows p.data
    p.extra p.history.first).map ?_
  intro J a f link result
  have w : Written a (fun i => (out (f i)).1.commit) :=
    ⟨p.data.pull link,result.first,p.extra.pull link⟩
  have log := Rounds.advance (l := fun i => (out (f i)).1)
    (ls := ls ∘ f) (label := tag ∘ f) (p.history.pull link) w result.second (p.id.pull link)
    (leaves.pull link) (p.compact.pull link)
  exact result.second.pair log

theorem Prepared.program (g : I → Oracle) (width : Counter e n)
    {choice : I → Bits} (q : Params e u) (bits : Computes u choice) :
    Calls e .simulation g (fun i =>
      record (tag i) (ls i) (Privacy.program (n i) (ls i) (d i) (choice i) (g i)).1)
      (fun i => (Privacy.program (n i) (ls i) (d i) (choice i) (g i)).2) := by
  let out := fun i => Privacy.program (n i) (ls i) (d i) (choice i) (g i)
  let tree := fun i => RO.Merkle.build (3*n i) (d i).id (d i).height (d i).rows (g i)
  have leaves : Batch.Table e (fun i => leavesOf (out i).1) :=
    p.rows.eq fun _ x => (RO.Merkle.build_data _ _ _ _ _ x).symm
  refine (Traversal.root .simulation g ((Counter.const _ 3).mul width) p.id p.rows).bind ?_
  intro J a f link digest
  have w : Written a (fun i => (out (f i)).1.commit) :=
    ⟨p.data.pull link,digest,p.extra.pull link⟩
  have reply := (q.get bits).pull link
  have log := Rounds.advance (l := fun i => (out (f i)).1)
    (ls := ls ∘ f) (label := tag ∘ f) (p.history.pull link) w reply (p.id.pull link)
    (leaves.pull link) (p.compact.pull link)
  have frame := w.frame (ms := fun i => (ls (f i)).map Layer.message)
    (width.pull link) (p.history.first.pull link)
  have call := Calls.challenge (fun i => (tree (f i)).2) (q.pull link) frame (bits.map f)
  exact call.map fun _ more _ => (reply.pair log).pull more

end Uxn.ZK.Proof.Universal.Issue

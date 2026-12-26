import ZKVM.Proof.Universal.Streaming.Later
import ZKVM.Proof.Universal.Streaming.Reindex

/-! The base commitment retains two coefficient trees per column.
The quotient visits one coset at a time. The FRI word is compressed
before evaluation. After the challenges, only sampled coordinates need
to survive as opened rows, including for repeated oracle queries. -/
namespace Uxn.ZK.Proof.Universal.Streaming
open Geometry Circuit Protocol Proximity Uxn.ZK.Proof.Additive
variable {n c h k l s : Nat}
  (v : Circuit n c h k l s) (r : Circuit.Randomness c h k l s)
  (p : Setup c h) (x : Coefficients c h k)

def observe (u : Transcript × Journal.State) : Transcript × Oracle :=
  (u.1,u.2.oracle)

private def continueProof (tag : Bits) (after : Scalar c h → PrivateRows c h l)
    (b : Commitment (h+4)) (g : Journal.State)
    (ready : StableAt p x b (r.salt 0) n g.oracle) : Transcript × Journal.State :=
  let e := scalarExtra n c h
  let layer := base p x b (r.salt 0) tag e
  let result := later v r p x layer after g
  finish p x b (r.salt 0) tag e v.plan result.1 result.2 (by
    intro o more i
    exact ready o ((later_tail v r p x layer after g).extendsOracle.trans more) i)

private def follow (after : Scalar c h → PrivateRows c h l) (stage : Layer × Journal.State) :
    Transcript × Journal.State :=
  let z := later v r p x stage.1 after stage.2
  (v.plan.transcript z.1,z.2)

private def reference (cells : Storage c h k) (after : Scalar c h → PrivateRows c h l)
    (b : Layer) : Stream.Run Transcript :=
  let y := Engine.withAfter after ((FieldAt c h).read b.reply) (fun a => Engine.encode p a r.aux)
  Stream.sendBoard n [b] 1 (scalarExtra n c h) [] (board y) (r.salt 1) >>= fun a =>
    Engine.lastRound v r p b a cells y

private theorem follow_eq (after : Scalar c h → PrivateRows c h l) (stage : Layer × Journal.State) :
    follow v r p x after stage = reference v r p (dense p x) after stage.1 stage.2 :=
  later_eq v r p x stage.1 after stage.2

private theorem reference_eq (tag : Bits) (t : Witness c h k l) (g : Journal.State) :
    Engine.run v r tag t g =
      let q := Engine.plan c h
      let cells := Engine.encode q t.before r.base
      let z := Stream.sendBoard n [] 0 (scalarExtra n c h) tag (board cells) (r.salt 0) g
      reference v r q cells t.after z.1 z.2 :=
  let q := Engine.plan c h
  let cells := Engine.encode q t.before r.base
  bind_apply (Stream.sendBoard n [] 0 (scalarExtra n c h) tag (board cells) (r.salt 0))
    (reference v r q cells t.after) g

private theorem continue_eq (tag : Bits) (after : Scalar c h → PrivateRows c h l)
    (b : Commitment (h+4)) (g : Journal.State)
    (ready : StableAt p x b (r.salt 0) n g.oracle) :
    observe (continueProof v r p x tag after b g ready) =
      observe (follow v r p x after (b.layer tag (scalarExtra n c h) (full p x (r.salt 0)),g)) := by
  let layer := base p x b (r.salt 0) tag (scalarExtra n c h)
  have stayed := later_tail v r p x layer after g
  have same := finish_eq p x b (r.salt 0) tag (scalarExtra n c h) v.plan
    (later v r p x layer after g).1 (later v r p x layer after g).2
    (fun o more i => ready o (stayed.extendsOracle.trans more) i) stayed.last
  rw [← base_eq]
  simp only [observe,follow]
  exact same

private def runFrom (tag : Bits) (after : Scalar c h → PrivateRows c h l) :
    Stream.Run Transcript := fun g =>
  let stage := send p x n (scalarExtra n c h) tag (r.salt 0) g
  continueProof v r p x tag after stage.1 stage.2 (stable p x n (scalarExtra n c h) tag (r.salt 0) g)

private theorem runFrom_eq (tag : Bits) (after : Scalar c h → PrivateRows c h l) (g : Journal.State) :
    observe (runFrom v r p x tag after g) =
      observe (follow v r p x after
        (Stream.sendBoard n [] 0 (scalarExtra n c h) tag (board (dense p x)) (r.salt 0) g)) := by
  unfold runFrom
  rw [continue_eq,send_eq]

def run (tag : Bits) (t : Witness c h k l) : Stream.Run Transcript :=
  let plan := Engine.plan c h
  let x := coefficients plan t.before r.base
  runFrom v r plan x tag t.after

theorem run_eq (tag : Bits) (t : Witness c h k l) (g : Journal.State) :
    observe (run v r tag t g) = observe (Engine.run v r tag t g) := by
  simp only [run,runFrom_eq,follow_eq,dense_eq,reference_eq]

end Uxn.ZK.Proof.Universal.Streaming

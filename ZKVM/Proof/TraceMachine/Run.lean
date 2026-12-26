import ZKVM.Proof.TraceMachine.Produce

/-! The output used by the prover is computed by the machine from
the public invocation and private stdin. The validity proof supplies
the equality with the output in the security game. -/
namespace Uxn.ZK.Proof.Tracing
open Compiler Compute Uxn.ZK.Proof.Stream

variable {I : Type} {e : Source I} {n : I → Nat} {r : I → Run}

theorem output (p : Sources.Header e n (fun i => (r i).input))
    (total : Fits e.toClock (fun i => (r i).input.steps))
    (stdin : Stream.Produces e (fun i => Code.bits (r i).stdin)) :
    Stream.Produces e (fun i => Code.bits (r i).output) := by
  choose s ws h out run using fun i => (Global.start_iff ..).mp (r i).finished
  let q := fun i => Global.State.live (s i).host false
  let stop := fun i => Global.State.stopped (r i).output.exitCode
  let w := fun i => (r i).stdin
  have path (i : I) := Global.record_valid
    (show Global.Meets (s i).ticks (q i) (w i) ⟨ws i,(r i).output.exitCode⟩ from ⟨by nofun,run i⟩)
  have start := p.started h
  have exec (f : Writer) :=
    f.emit (q := q) (w := w) (r := stop) (p.remaining h (p.unarySteps total))
      start.state (supply stdin) (fun i => (path i).1)
  have log : Circuits.Writes e ws := by
    refine (exec events).congr fun i => ?_
    exact (events_data ..).trans (congrArg Sources.marked (path i).2)
  have code : Stream.Produces e (fun i => Sources.exit (r i).output.exitCode) :=
    (exec status).congr fun i => by simp [Writer.data,status,stop]
  refine ((start.events.append log).bits.append code).congr fun i => ?_
  exact congrArg (fun z => Sources.writes z ++ Sources.exit (r i).output.exitCode) (out i).symm

end Uxn.ZK.Proof.Tracing

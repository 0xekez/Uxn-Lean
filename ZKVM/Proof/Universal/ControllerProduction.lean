import ZKVM.Proof.Universal.GeneralMachine
import ZKVM.Proof.Universal.ControllerBoot
import ZKVM.Proof.Universal.ControllerObserved

/-! Produce the entire private CPU and host witness on the exact input
tapes of the prover. The initial frame is reconstructed from the ROM
and the presence of arguments. All remaining messages originate in
the execution transducer. -/
namespace Uxn.ZK.Proof.Universal
open Uxn.ZK.Proof.Stream

namespace Controller.Capture

theorem captured {I : Type} {e : Source I} {n : I → Nat} (r : I → Run)
    (hdr : Sources.Header e n (fun i => (r i).input))
    (bytes : Stream.Produces e (fun i => Code.bits (r i).stdin)) :
    Compact.Captured e (fun i => (r i).input)
      (fun i => (trace cpu (r i).input (r i).stdin).rows) := by
  let xs := fun i => tape (r i).input.args (r i).stdin
  let s := fun i => boot (r i).input
  have b := start hdr (fun i => (r i).finished.1)
  have a := input (w := fun i => (r i).stdin) hdr bytes
  have machine := walking (xs := xs) (s := s) control packet (advance step) Compiler.frame b a
  refine machine.first.congr fun i => ?_
  have transcript := history_all (x := (r i).input) (first (r i)) (xs i) ⟨tape_ne _ _,rfl⟩
  exact congrArg (List.flatMap Compiler.frame) transcript.result

end Controller.Capture

open Controller Sources

theorem uxn_stream : uxn.SourceStream := by
  intro u grid log
  have path (i : Production) : Console.Path (inputs i).args (inputs i).steps
      (Console.initial (inputs i)) false (Processor.samples i) (outputs i) :=
    (Console.path_iff _).mpr (execution.honest i.2).2.1
  have data := Capture.captured (r := fun i : Production => i.2) prove_header.1 prove_header.2
  exact Compact.complete grid log (fun i => Limits.schedule i.1 (execution.honest i.2).1) path data

end Uxn.ZK.Proof.Universal

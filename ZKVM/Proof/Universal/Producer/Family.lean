import ZKVM.Proof.Universal.Producer.Schedule
import ZKVM.Proof.Universal.Producer.Budget
import ZKVM.Proof.Universal.Checker.Family
import ZKVM.Proof.Universal.Processor

/-! Lift the generic producer and verifier compilers to the same
family. The public statement and its layout are available to both
machines. Only the assignment uses the prover's stdin. -/
namespace Uxn.ZK.Proof.Universal
open Compute Uxn.ZK.Proof.Stream Sources

namespace Family
variable {W : Type} {front : Front W} (f : Family front)

abbrev Dimensions {I : Type} (e : Source I) (u : Env I) (n : I → Nat)
    (x : I → PublicInput) (y : I → PublicOutput) :=
  Producer.Shape e u n
    (fun i => (f.task (n i) (x i) (y i)).capacity)
    (fun i => (f.task (n i) (x i) (y i)).height)
    (fun i => (f.task (n i) (x i) (y i)).base)
    (fun i => (f.task (n i) (x i) (y i)).aux)
    (fun i => (f.task (n i) (x i) (y i)).slots)

def LinearRows := ∀ {I : Type} {e : Source I} {n : I → Nat}
    {x : I → PublicInput} {y : I → PublicOutput},
    Header e n x → Stream.Produces e (fun i => Code.bits (y i)) →
    Fits e.toClock (fun i => (x i).steps) →
    Fits e.toClock (fun i => 2^((f.task (n i) (x i) (y i)).height+4))

def GateStreams := ∀ {I : Type} {e : Source I} {u : Env I} {n : I → Nat}
    {x : I → PublicInput} {y : I → PublicOutput},
    Header e n x → Stream.Produces e (fun i => Code.bits (y i)) →
    f.Dimensions e u n x y → (∀ i, (x i).rom.size ≤ 0xff00) →
    Producer.Gates e u (fun i => (f.task (n i) (x i) (y i)).circuit)

def WitnessStream := ∀ {u : Env Production},
    f.Dimensions Sources.prove u Prod.fst inputs outputs →
    Producer.Assignment Sources.prove u (fun i => f.source i.1 i.2)

variable {f} {I : Type} {e : Source I} {n : I → Nat} {x : I → PublicInput} {y : I → PublicOutput}

theorem parameters (shape : f.Shape) (rows : f.LinearRows)
    (head : Header e n x) (out : Stream.Produces e (fun i => Code.bits (y i)))
    (steps : Fits e.toClock (fun i => (x i).steps)) :
    ∃ u, f.Dimensions e u n x y := by
  obtain ⟨u,sub,_,sec,cap,height,k,l,s⟩ := shape.counts (y := y) head out (Params.empty _)
  exact ⟨u,⟨⟨sub,cap,height,rows (y := y) head out steps⟩,sec,k,l,s⟩⟩

theorem locations (layout : f.Layout) {u : Env I} (head : Header e n x)
    (out : Stream.Produces e (fun i => Code.bits (y i))) (q : f.Dimensions e u n x y) :
    Producer.Locations e u (fun i => (f.task (n i) (x i) (y i)).circuit) :=
  Producer.Locations.ofLayout (layout (y := y) head out q.params q.security q.capacity q.height
    q.base q.aux q.shifts)

private theorem asMessage (x : PublicInput) (y : PublicOutput)
    (z : Protocol.Transcript × Oracle) :
    Drawing.proofBytes (Protocol.statement (x,y)) (Code.bits y) z =
      Uxn.ZK.Proof.Privacy.message x y z := rfl

open private deliver from ZKVM.Proof.Universal.Privacy.Distance in
private theorem sent (f : Family front) (i : Production) (r : Coins) (g : Oracle) :
    let t := f.task i.1 (inputs i) (outputs i)
    let label := Protocol.statement (inputs i,outputs i)
    let bits := Circuit.random i.1 t.capacity t.height t.base t.aux t.slots r
    Drawing.proofBytes label (Code.bits (outputs i))
      (t.circuit.prove label (f.source i.1 i.2) bits g) =
        real (raw front (f.argument f.simulation)) i.1 i.2 r g := by
  dsimp only [Sources.inputs,Sources.outputs]
  rw [asMessage]
  exact (deliver f i.1 i.2 r g).symm

variable (run : Producer.Issuance) (shape : f.Shape) (rows : f.LinearRows) (layout : f.Layout)
    (gates : f.GateStreams)
include run shape rows layout gates

theorem prover (trace : f.WitnessStream) :
    Executable.Producer.Ready (raw front (f.argument f.simulation)) := by
  have head := prove_header.1
  have out := Producer.outputStream
  obtain ⟨u,p⟩ := parameters (y := outputs) shape rows head out prove_steps
  have slots := locations (y := outputs) layout head out p
  have ok := gates (y := outputs) head out p (fun i => (execution.honest i.2).1)
  have done := Producer.scheduleProver run p (head.label (y := outputs) out)
    out slots ok (trace p)
  exact Drawing.Scheduled.congr done (sent f)

theorem simulator : Drawing.Scheduled Sources.simulate
    (fun i => (f.argument f.simulation).simulate i.1 i.2.input i.2.output) .simulation := by
  obtain ⟨head,out⟩ := simulate_header
  obtain ⟨u,p⟩ := parameters (y := outputs) shape rows head out simulate_steps
  have slots := locations (y := outputs) layout head out p
  have ok := gates (y := outputs) head out p (fun i => (execution.honest i.2).1)
  exact Producer.scheduleSimulator run p (head.label (y := outputs) out) slots ok

theorem programs (trace : f.WitnessStream) : Programs front (f.argument f.simulation) where
  prove := prover run shape rows layout gates trace
  simulate := simulator run shape rows layout gates
  checkBytes := verifier _ shape layout
  succinct := f.succinct _

end Family

theorem Processor.programs (p : Processor) (run : Producer.Issuance)
    (shape : p.family.Shape) (layout : p.family.Layout) (gates : p.family.GateStreams)
    (trace : p.family.WitnessStream) : Programs execution p.argument :=
  Family.programs run shape (fun h _ steps => Producer.gridFits h steps) layout gates trace

end Uxn.ZK.Proof.Universal

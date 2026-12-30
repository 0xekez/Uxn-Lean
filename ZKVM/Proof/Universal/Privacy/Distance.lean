import ZKVM.Proof.Universal.Privacy.Bound
import ZKVM.Proof.Universal.Family

/-! Connect the simulated and real producers to the actual receipt encoding. -/
namespace Uxn.ZK.Proof.Privacy
open Protocol Code

def message (x : PublicInput) (y : PublicOutput) (out : Transcript × Oracle) :
    Option Bits × Oracle :=
  (some (bits y ++ bits (Serial.encode (statement (x,y)) out.1)),out.2)

theorem nat_length (n : Nat) : (bits n).length = n+1 := by
  change (List.replicate n true ++ [false]).length = _
  rw [List.length_append,List.length_replicate]
  rfl

theorem run_length (r : Run) (s : ByteArray) :
    (bits (r,s)).length = (bits r.input).length +
      ((bits r.stdin).length + (r.input.steps + 1 + (bits r.output).length)) +
      (bits s).length := by
  change (bits r.input ++ (bits r.stdin ++ (bits r.input.steps ++ bits r.output)) ++
    bits s).length = _
  simp only [List.length_append,nat_length]

end Uxn.ZK.Proof.Privacy

namespace Uxn.ZK.Proof.Universal
open Code Protocol
open Uxn.ZK.Proof.Privacy (message)

variable {W : Type} {front : Front W}

namespace Family
variable (f : Family front)

/-- One witness-independent producer for all chooser and observer machines. -/
def simulation : Simulation := fun n x y r g =>
  let label := statement (x,y)
  let out := (f.task n x y).circuit.simulate label r g
  (some (bits (Serial.encode label out.1)),out.2)

def Space := ∀ n x y, 4*n*((f.task n x y).slots+1) ≤ 2^(f.task n x y).height

variable (n : Nat) (run : Run)

def need :=
  let i := f.task n run.input run.output
  Privacy.extent n i.capacity i.height (i.base+i.aux) i.slots +
    Privacy.coinsNeeded n i.capacity i.height i.base i.aux i.slots

def source := f.assignment n run.input run.output (front.trace run.input run.stdin)

private theorem receipt (x : PublicInput) (y : PublicOutput) (out : Transcript × Oracle) :
    ((some (Whole.receipt x (y,out.1))).map bits,out.2) = message x y out := rfl

private theorem deliver (r : Coins) (g : Oracle) :
    let i := f.task n run.input run.output
    let out := i.circuit.prove (statement (run.input,run.output)) (f.source n run)
      (Circuit.random n i.capacity i.height i.base i.aux i.slots r) g
    real (raw front (f.argument f.simulation)) n run r g = message run.input run.output out := by
  simp only [real,raw,(Interpreter.execute_iff ..).mpr run.finished,argument,Engine.prove_eq,source]
  exact receipt run.input run.output _

end Family
end Uxn.ZK.Proof.Universal

import ZKVM.Proof.Universal.Privacy.Bound
import ZKVM.Proof.Universal.Family
import ZKVM.Proof.Privacy.Poly

/-!
Specialize the two-tape bound to the actual statement encoding, the
observer's private saved bytes and the proof bytes in the receipt.
-/
namespace Uxn.ZK.Proof.Universal
open Code Protocol
open Uxn.ZK.Proof.Privacy (header message watch budget)

variable {W : Type} {front : Front W}

namespace Family
variable (f : Family front)

/-- One witness-independent producer for all chooser and observer machines. -/
def simulation : Simulation := fun n x y r g =>
  let label := statement (x,y)
  let out := (f.task n x y).circuit.simulate label r g
  (some (bits (Serial.encode label out.1)),out.2)

def Space := ∀ n x y, 4*n*((f.task n x y).slots+1) ≤ 2^(f.task n x y).height

variable (w : Cost.PPT) (n : Nat) (run : Run) (saved : ByteArray) (s : Coins)

def calls := budget w (header n run saved) (f.task n run.input run.output).circuit.cap

def charge (length : Nat) :=
  Privacy.fee (f.task n run.input run.output).height length (f.calls w n run saved)

def need :=
  let i := f.task n run.input run.output
  Privacy.extent n i.capacity i.height (i.base+i.aux) i.slots +
    Privacy.coinsNeeded n i.capacity i.height i.base i.aux i.slots

def observer :=
  watch w s (header n run saved) (statement (run.input,run.output))
    (f.task n run.input run.output).circuit.cap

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

private theorem observed (out : Transcript × Oracle) {cap : Nat}
    (size : (Serial.encode (statement (run.input,run.output)) out.1).size ≤ cap) :
    (Uniform.evaluate w n run.input saved s (message run.input run.output out)).toNat =
    ((watch w s (header n run saved) (statement (run.input,run.output)) cap).verdict out).toNat := by
  let bytes := Serial.encode (statement (run.input,run.output)) out.1
  have le : (header n run saved ++ bits bytes).length ≤ (header n run saved).length + (9*cap+1) := by
    rw [List.length_append,Sources.array_size]
    dsimp only [bytes]
    omega
  dsimp only [bytes] at le
  simp only [Uxn.ZK.Proof.View.Watch.verdict,watch,if_pos le]
  simp only [Uniform.evaluate,message,header,List.append_assoc]
  rfl

private theorem actual (r : Coins) (g : Oracle) :
    (Uniform.evaluate w n run.input saved s
      (real (raw front (f.argument f.simulation)) n run r g)).toNat =
    (Privacy.witness (f.task n run.input run.output).circuit (f.source n run)
      (statement (run.input,run.output)) (f.observer w n run saved s) r g).toNat := by
  let i := f.task n run.input run.output
  let label := statement (run.input,run.output)
  let u := Circuit.random n i.capacity i.height i.base i.aux i.slots r
  rw [f.deliver]
  simp only [Privacy.witness,observer]
  exact observed w n run saved s (i.circuit.prove label (f.source n run) u g)
    (cap := i.circuit.cap) (Circuit.bounded i.circuit label (f.source n run) u g
      (Circuit.salt_size r))

set_option maxHeartbeats 40000 in
private theorem ideal (r : Coins) (g : Oracle) :
    (Uniform.evaluate w n run.input saved s
      (view (f.argument f.simulation) n run r g)).toNat =
    (Privacy.sim (f.task n run.input run.output).circuit (statement (run.input,run.output))
      (f.observer w n run saved s) r g).toNat := by
  have point := observed w n run saved s
    ((f.task n run.input run.output).circuit.simulate (statement (run.input,run.output)) r g)
    (cap := (f.task n run.input run.output).circuit.cap)
    (Privacy.simulator_size (f.task n run.input run.output).circuit _ r g)
  simp only [view,argument,simulation,Option.map_some,Privacy.sim,observer,message] at point ⊢
  exact point

theorem distance (space : f.Space) (t : RO.History) {u v : Nat}
    (hu : f.need n run ≤ u) (hv : f.need n run ≤ v) :
    Uniform.Distance (3*n) (2^v*f.charge w n run saved t.length) u t
      (Uniform.measure w n v (real (raw front (f.argument f.simulation))) s run saved)
      (Uniform.measure w n v (view (f.argument f.simulation)) s run saved) := by
  let i := f.task n run.input run.output
  have room : Privacy.Room n i.capacity i.height i.base i.aux i.slots u v :=
    ⟨(Nat.le_add_right ..).trans hu,(Nat.le_add_left ..).trans hv⟩
  have ok : i.circuit.Honest (f.source n run) := f.realize n _ _ _ (front.honest run)
  simp only [Uniform.Distance,Uniform.measure,actual,ideal]
  exact Privacy.gap i.circuit (f.source n run) (statement (run.input,run.output))
    (f.observer w n run saved s) room t (space n _ _) ok

end Family
end Uxn.ZK.Proof.Universal

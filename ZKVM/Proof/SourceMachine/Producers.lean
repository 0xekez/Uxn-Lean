import ZKVM.Proof.SourceMachine.Inputs

/-! The producer clocks use the exact machine input tuples from ZK. -/
namespace Uxn.ZK.Proof.Sources
open Compiler Compute Uxn.ZK.Proof.Stream Code

theorem tuple_size {A B : Type} [Code A] [Code B] (a : A) (b : B) :
    (bits (a,b)).length = (bits a).length + (bits b).length := List.length_append

theorem log_le (x : PublicInput) : x.logSteps ≤ (bits x).length := by
  change x.logSteps ≤ (bits (x.toInvocation,x.logSteps)).length
  rw [tuple_size,nat_size]
  omega

abbrev Production := Nat × Run
abbrev inputs (i : Production) := i.2.input
abbrev outputs (i : Production) := i.2.output

def proveClock : Clock Production where
  scale i := i.1 + (inputs i).logSteps
  span i := (bits (inputs i,i.2.stdin)).length + (inputs i).steps + 1
  positive _ := Nat.succ_pos _

def prove : Source Production where
  toClock := proveClock
  data i := bits (i.1,inputs i,i.2.stdin,(inputs i).steps)
  fits := by
    refine ((Fits.span proveClock).add (.small (Poly.base.add (Poly.const 1)))).mono ?_
    intro i
    simp only [proveClock,tuple_size,nat_size]
    omega

theorem prove_header : Header prove Prod.fst inputs ∧
    Stream.Produces prove (fun i => bits i.2.stdin) := by
  have data := header (e := prove) (n := Prod.fst) (x := inputs)
    (s := fun i => bits (i.2.stdin,(inputs i).steps)) (Stream.Produces.data _)
    (Poly.base.mono (fun _ => Nat.le_add_right ..))
    (Poly.base.mono (fun _ => Nat.le_add_left ..))
  exact ⟨data.1,(Parse.stdin.split (e := prove) (x := fun i : Production => i.2.stdin)
    (s := fun i => bits (inputs i).steps) data.2).first⟩

theorem prove_steps : Fits prove.toClock (fun i => (inputs i).steps) :=
  (Fits.span proveClock).mono (fun _ => (Nat.le_add_left ..).trans (Nat.le_succ _))

def imitation (i : Production) := bits (i.1,inputs i,outputs i,(inputs i).steps)

def simulate : Source Production :=
  single ⟨fun i => (imitation i).length,imitation,Poly.base⟩

theorem simulate_header : Header simulate Prod.fst inputs ∧
    Stream.Produces simulate (fun i => bits (outputs i)) := by
  have data := header (e := simulate) (n := Prod.fst) (x := inputs)
    (s := fun i => bits (outputs i,(inputs i).steps)) (Stream.Produces.data _)
    (Poly.base.mono (by
      intro i
      change i.1 ≤ (imitation i).length
      simp only [imitation,tuple_size,nat_size]; omega))
    (Poly.base.mono (by
      intro i
      change (inputs i).logSteps ≤ (imitation i).length
      have := log_le (inputs i)
      simp only [imitation,tuple_size]; omega))
  exact ⟨data.1,(Parse.output.split (e := simulate) (x := outputs)
    (s := fun i => bits (inputs i).steps) data.2).first⟩

theorem simulate_steps : Fits simulate.toClock (fun i => (inputs i).steps) := by
  refine Fits.small (Poly.base.mono ?_)
  intro i
  change (inputs i).steps ≤ (imitation i).length
  simp only [imitation,tuple_size,nat_size]
  omega

end Uxn.ZK.Proof.Sources

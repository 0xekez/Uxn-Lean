import ZKVM.Proof.Universal.ControllerProduction
import ZKVM.Proof.Universal.GateMachine.Uxn
import ZKVM.Proof.Universal.GeneralMachine
import ZKVM.Proof.Universal.Scale.Verify

/-! The UXN STARK. The command line keeps the oracle in paged form.
The specification observes its full table and supplies coins by position. -/
namespace Uxn.ZK.Proof.Whole
open Universal

private def prover (n : Nat) (x : PublicInput) (w : Stdin) (r : Coins) (g : Oracle) :=
  let z := Scale.issue n x w (.scheduled r) g
  (z.1, z.2.oracle)

private def verifier (n : Nat) (x : PublicInput) (z : Receipt) (g : Oracle) :=
  Scale.inspect n x z (Paged.start g)

private theorem system_eq :
    (⟨prover, verifier⟩ : System) = Universal.system execution uxn.argument := by
  refine congrArg₂ System.mk ?_ ?_
  · funext n x w r g
    exact Scale.issue_correct n x w (.scheduled r) g
  · funext n x z g
    rw [verifier, Scale.inspect_correct, Paged.start_eq, Universal.system]

/-- One prover and verifier for all UXN programs, with their security proof. -/
def impl : Impl :=
  ⟨⟨prover, verifier⟩, by
    rw [system_eq]
    exact uxn.secure (uxn_programs uxn_local uxn_stream)⟩

theorem impl_val : impl.val = Universal.system execution uxn.argument := system_eq

/-- The packed and scheduled coin sources give exactly the specified receipt
and updated oracle when read at their corresponding machine positions. -/
theorem issue_eq (n : Nat) (x : PublicInput) (w : Stdin) (a : Scale.Source) (g : Oracle) :
    let z := Scale.issue n x w a g
    (z.1, z.2.oracle) = impl.val.prove n x w (a.coins ⟨n,x,w⟩) g := by
  rw [impl_val]
  exact Scale.issue_correct n x w a g

/-- Keeping the oracle paged preserves the decision on every receipt. -/
theorem inspect_eq (n : Nat) (x : PublicInput) (z : Receipt) (g : Paged.State) :
    Scale.inspect n x z g = impl.val.verify n x z g.oracle := by
  rw [impl_val]
  exact Scale.inspect_correct n x z g

/-- The prover emits a receipt with output `y` exactly when this input
finishes with `y` within its deadline. This holds for every coin tape. -/
theorem issue_iff (n : Nat) (x : PublicInput) (w : Stdin) (y : PublicOutput)
    (a : Scale.Source) (g : Oracle) :
    (Scale.issue n x w a g).1.map Receipt.output = some y ↔ Executes x w y := by
  rw [← Interpreter.execute_iff, Scale.issue]
  cases Interpreter.execute x w <;> rfl

/-- Honest runs verify with the very oracle returned by the prover. -/
theorem issue_complete (n : Nat) (run : Run) (a : Scale.Source) (g : Oracle) :
    let z := Scale.issue n run.input run.stdin a g
    ∃ r, z.1 = some r ∧ r.output = run.output ∧ Scale.inspect n run.input r z.2 = true := by
  have h := impl.property.complete n run (a.coins ⟨n,run.input,run.stdin⟩) g
  rw [← issue_eq] at h
  simpa only [inspect_eq] using h

end Uxn.ZK.Proof.Whole

import ZKVM.Proof.Protocol.Sound
import ZKVM.Proof.Protocol.Verify

/-!
End-to-end soundness criterion. The machine refinement condition
concerns successful parses only. The interactive condition is about
fixed tables and the algebraic test. Neither condition quantifies
over forgers or counts tapes.
-/
namespace Uxn.ZK.Proof.Protocol
open Cost System.ofMachines

abbrev Tests := Nat → PublicInput → PublicOutput → Test

def Checks (v : Machine) (degree n : Nat) (tests : Tests) :=
  ∀ x z h, z.proofBytes.size ≤ overhead degree n x →
    let result := runVerifier v degree n x z h
    result.1 = some [true] →
    ∃ proof, verify n (tests n x z.output) proof h = (true,result.2)

def Interactive (tests : Tests) (n : Nat) :=
  ∃ r : Rule n, ∀ x y, (¬ ∃ w, Executes x w y) → Rejects r (tests n x y)

theorem transfer (p v : Machine) (degree : Nat) (tests : Tests)
    (checked : ∀ n, 0 < n → Checks v degree n tests)
    (soundness : ∀ n, 0 < n → Interactive tests n) :
    Sound (System.ofMachines p v degree) := by
  apply sound
  intro n pos
  obtain ⟨r,invalid⟩ := soundness n pos
  refine ⟨r,?_⟩
  intro x z h size ok
  obtain ⟨proof,replay⟩ := checked n pos x z h size ok
  have logged := accepted (show (verify n (tests n x z.output) proof h).1 = true by rw [replay])
  rw [replay] at logged
  obtain ⟨ms,log,fail⟩ := logged
  refine ⟨ms,log,fun safe cells => ?_⟩
  by_contra no
  exact fail r safe cells (invalid x z.output no)

end Uxn.ZK.Proof.Protocol

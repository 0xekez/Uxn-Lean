import ZKVM.Proof.Protocol.Rule
import ZKVM.Proof.Protocol.Clock

/-!
Use the verifier and clocks from the specification. The test below
is a proof-side representation of the forgery event. Its length
cutoff only discards messages that the forger cannot write.
-/
namespace Uxn.ZK.Proof.Protocol
open RO Cost System.ofMachines
open Code (bits decode)

noncomputable def runVerifier (v : Machine) (degree n : Nat) (x : PublicInput) (z : Receipt) :=
  v.eval .readOnly (verifierTicks degree n x z.output) (bits (n,x,z)) (fun _ => false)

def Connects (v : Machine) (degree n : Nat) (r : Rule n) : Prop :=
  ∀ x z h, z.proofBytes.size ≤ overhead degree n x →
    (runVerifier v degree n x z h).1 = some [true] →
    let g := (runVerifier v degree n x z h).2.table
    ∃ ms, Logged n g ms ∧
      (r.safe (view n g ms) → (∀ e ∈ view n g ms, Opens n g e) → ∃ w, Executes x w z.output)

namespace Game
variable (a : Forger) (v : Machine) (degree n : Nat)

open Classical in
private noncomputable def test (msg : Option Bits) : Read Bool :=
  match decode (PublicInput × Receipt) msg with
  | none => pure false
  | some (x,z) =>
    if (bits (x,z)).length ≤ limit a n ∧ z.proofBytes.size ≤ overhead degree n x then do
      let out ← runVerifier v degree n x z
      return decide (out = some [true] ∧ ¬ ∃ w, Executes x w z.output)
    else pure false

noncomputable def play : Interaction := fun c => a.eval .readOnly (bits n) c >>= test a v degree n

theorem reads (c : Coins) : Reads (budget a degree n) (play a v degree n c) := by
  refine (Reads.ppt a _ _).bind ?_
  intro msg
  unfold test
  split
  · exact .result false _
  · split
    · next x z _ ok =>
      have machine := Reads.machine v (verifierTicks degree n x z.output) v.start
        (fun | .io => bits (n,x,z) | _ => []) (fun _ => false)
      exact (machine.bind (n := 0) (fun _ => .result _ _)).weaken (verifier_limit _ _ _ x z ok.1)
    · exact .result false _

theorem played (p : Machine) :
    forgery (System.ofMachines p v degree) a n = (play a v degree n).outcome := by
  classical
  funext r
  let f := a.eval .readOnly (bits n) r.split.2 {tape := r.split.1}
  unfold forgery
  dsimp only
  change _ = (test a v degree n f.1 f.2).1
  unfold test
  cases eq : decode (PublicInput × Receipt) f.1 with
  | none => rfl
  | some pair =>
    obtain ⟨x,z⟩ := pair
    have len := ppt_limit a n r.split.2 {tape := r.split.1} (decoded eq)
    dsimp only
    change decide ((if z.proofBytes.size ≤ overhead degree n x then
      (runVerifier v degree n x z f.2).1 == some [true] else false) = true ∧
      ¬ ∃ w, Executes x w z.output) = _
    by_cases size : z.proofBytes.size ≤ overhead degree n x
    · rw [if_pos size,if_pos ⟨len,size⟩]
      simp [StateT.bind,pure,bind,StateT.pure]
    · rw [if_neg size,if_neg (fun ok => size ok.2)]
      simp
      rfl

theorem fail {r : Rule n} (refine : Connects v degree n r) (c h : Coins)
    (win : (play a v degree n c {tape := h}).1 = true) :
    ¬ r.Faithful (play a v degree n c {tape := h}).2.table := by
  classical
  let f := a.eval .readOnly (bits n) c {tape := h}
  change (test a v degree n f.1 f.2).1 = true at win
  change ¬ r.Faithful (test a v degree n f.1 f.2).2.table
  unfold test at win ⊢
  cases eq : decode (PublicInput × Receipt) f.1 with
  | none => rw [eq] at win; contradiction
  | some pair =>
    obtain ⟨x,z⟩ := pair
    rw [eq] at win
    dsimp only at win ⊢
    split at win
    · next ok =>
      rw [if_pos ok]
      have yes : (runVerifier v degree n x z f.2).1 = some [true] ∧ ¬ ∃ w, Executes x w z.output :=
        of_decide_eq_true win
      obtain ⟨ms,log,extract⟩ := refine x z f.2 ok.2 yes.1
      intro clean
      exact yes.2 (extract (clean ms log).1 (clean ms log).2)
    · contradiction

end Game
end Uxn.ZK.Proof.Protocol

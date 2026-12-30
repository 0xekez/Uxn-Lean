import ZKVM.Proof.Oracles.Machines

/-! Each tree contains all the parties in one game. The observer
continues in the producer's state. The verifier continues in the
forger's state. Coin interleaving is the one in ZK.lean. -/
namespace Uxn.ZK.Proof.Oracles
open Code
noncomputable section

def honest (P : Protocol) (n : Nat) (r : Run) (c : Coins) : Tree Bool :=
  (P.prove n r.input r.stdin c).bind fun
    | none => .done false
    | some z => if z.output = r.output then P.verify n r.input z else .done false

def Completes (o : Service) (P : Protocol) : Prop :=
  ∀ n r c (s : o.State), ((honest P n r c).run o s).1 = true

theorem honest_read (P : Protocol) (n r c) : (honest P n r c).ReadOnly := by
  refine (P.prove_read ..).bind ?_
  rintro (_|z)
  · exact .done _
  · dsimp only
    split
    · exact P.verify_read ..
    · exact .done _

theorem completes_iff (P : Protocol) : Completes reference P ↔ Complete P.system := by
  unfold Completes Complete
  refine forall_congr' fun n => forall_congr' fun r => forall_congr' fun c =>
    @forall_congr' Oracle _ _ fun g => ?_
  simp only [honest,Tree.run_bind,Protocol.prove_eq]
  generalize he : P.system.prove n r.input r.stdin c g = z
  rcases z with ⟨_|z,h⟩
  · simp [Tree.run,he]
  · by_cases eq : z.output = r.output
    · simp [eq,Protocol.verify_eq,he]
    · simp [eq,Tree.run,he]

open Classical in
def attempt (P : Protocol) (A : Forger) (n : Nat) (coins : Coins) : Tree Bool :=
  (ppt A .readOnly (bits n) coins).bind fun msg =>
    match decode (PublicInput × Receipt) msg with
    | none => .done false
    | some (x,z) => (P.verify n x z).bind fun b =>
        .done (decide (b = true ∧ ¬ ∃ w, Executes x w z.output))

def attack (o : Service) (P : Protocol) (A : Forger) : Game :=
  fun n r => (attempt P A n r.split.2).eval o r.split.1

theorem attempt_read (P : Protocol) (A : Forger) (n c) : (attempt P A n c).ReadOnly := by
  refine (ppt_read ..).bind ?_
  intro msg
  split
  · exact .done _
  · exact (P.verify_read ..).bind fun _ => .done _

theorem attack_eq (P : Protocol) (A : Forger) : attack reference P A = forgery P.system A := by
  classical
  funext n r
  simp only [attack,Tree.eval,attempt,Tree.run_bind,ppt_eq,forgery]
  cases decode (PublicInput × Receipt) (A.eval .readOnly (bits n) r.split.2
      (reference.start r.split.1)).1 with
  | none => rfl
  | some z =>
    rcases z with ⟨x,z⟩
    rw [Tree.run_bind]
    change decide (((P.verify n x z).run reference _).1 = true ∧ ¬ ∃ w, Executes x w z.output) = _
    rw [Protocol.verify_eq]

abbrev Party := Nat → Run → Coins → Tree (Option Bits)

def actual (P : Protocol) : Party := fun n r c =>
  (P.prove n r.input r.stdin c).bind fun z => .done (z.map bits)

def simulated (M : Simulator) : Party := fun n r c =>
  (ppt M .simulation (bits (n,r.input,r.output,r.input.steps)) c).bind fun msg =>
    .done (msg.map (bits r.output ++ ·))

def interpret (F : Party) : Producer := fun n r c => (F n r c).run reference

theorem interpret_actual (P : Protocol) : interpret (actual P) = real P.system := by
  funext n r c h
  simp only [interpret,actual,Tree.run_bind,Protocol.prove_eq]
  rfl

theorem interpret_simulated (M : Simulator) : interpret (simulated M) = ideal M := by
  funext n r c h
  simp only [interpret,simulated,Tree.run_bind,ppt_eq]
  rfl

end
end Uxn.ZK.Proof.Oracles

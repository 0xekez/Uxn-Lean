import ZKVM.Transparent.Machine
import ZKVM.Proof.Oracles.Transfer

/-! The probability statements here concern the public finite-tape games.
A table is used only in proving that the total function and lazy sampling
give the same counts for every polynomial-time forger. -/
namespace Uxn.ZK.Transparent
open Proof.Oracles
open Proof.Seed (read)
open Code (bits decode)

variable (P : Protocol)

noncomputable def evaluate (H : Oracle) : System where
  prove n x w r := read H (P.prove n x w r)
  verify n x z := read H (P.verify n x z)

theorem efficient_eval : Efficient (evaluate P) := by
  refine ⟨machine .readOnly P.prover,machine .readOnly P.verifier,P.degree,?_⟩
  intro H n x
  constructor
  · intro w r
    simp only [evaluate,Protocol.prove,read_bind,Proof.Seed.read,machine_eval]
    rfl
  · intro z
    change read H (P.verify n x z) =
      if z.proofBytes.size ≤ Proof.System.ofMachines.overhead P.degree n x then
        (machine .readOnly P.verifier).eval H.read
          (Proof.System.ofMachines.verifierTicks P.degree n x z.output) (bits (n,x,z))
          (fun _ => false) == some [true]
      else false
    rw [Protocol.verify,machine_eval]
    split <;> simp only [*,read_bind,Proof.Seed.read]

theorem complete_eval (ok : Proof.Complete P.system) (H : Oracle) :
    Complete (evaluate P H) := by
  intro n r c
  have yes : read H (honest P n r c) = true :=
    (Proof.Seed.resolve_tree H _ (honest_read P n r c)).matches.unique
      ⟨[],fun g _ => (completes_iff P).mpr ok n r c g⟩
  rw [honest,read_bind] at yes
  simp only [evaluate]
  cases h : read H (P.prove n r.input r.stdin c) with
  | none => rw [h] at yes; contradiction
  | some z =>
    rw [h] at yes
    by_cases eq : z.output = r.output
    · exact ⟨z,rfl,eq,by simpa only [eq,if_true] using yes⟩
    · simp [eq,Proof.Seed.read] at yes

theorem forgery_eq (A : Forger) :
    forgery (evaluate P) A = attack indexed P (player A) := by
  classical
  funext n c
  have idx : Game.withOracle.keyIndex = keyIndex := funext keyIndex_eq
  simp only [forgery,Game.withOracle,idx,attack,indexed_read,attempt,read_bind,
    ppt,player,adversary_eval,Cost.PPT.eval,evaluate]
  cases decode (PublicInput × Receipt)
    (A.machine.eval (Oracle.read (c.split.1 ∘ keyIndex)) (((bits n).length+2)^A.degree) (bits n) c.split.2) with
  | none => rfl
  | some p => cases p; rw [read_bind]; rfl

end Uxn.ZK.Transparent

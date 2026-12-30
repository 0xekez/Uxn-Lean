import ZKVM.Transparent.Refinement
import ZKVM.Proof.Seed.Resident
import ZKVM.Proof.Seed.Verify
import ZKVM.Proof.Seed.Family
import ZKVM.Proof.Universal.Scale.Entropy

/-! The independently masked transcript is the intermediate distribution in
the seed expansion proof. Batched hashing preserves the evaluations of
the clocked machines in the lazy-sampling semantics. -/
namespace Uxn.ZK.Transparent
open Proof.Universal
open Proof.Seed (Blocks)
open Proof.Oracles (Protocol)
open private Proof.Seed.answer Proof.Seed.batch Proof.Seed.batch_correct from ZKVM.Proof.Seed.Family

private def domain := Proof.Seed.Shake.absorb Proof.Seed.Shake.init "UXN-ZK-RO-v1".toUTF8

/-- SHAKE256 instantiation with shared hashing of 512-bit output blocks.
The security theorems quantify over an ideal random function. -/
def publicHash : Blocks := ⟨Proof.Seed.answer domain,Proof.Seed.batch domain,Proof.Seed.batch_correct domain⟩

variable (H : Blocks) (n : Nat) (x : PublicInput) (w : Stdin)

def maskedReceipt (p : Coins) : Option Receipt :=
  (Interpreter.execute x w).map fun y =>
    let h := Limits.depth n x
    let label := Proof.Protocol.statement (x,y)
    let rand := Circuit.random n (uxn.cap n x y) h (uxn.width n x y) 14 (h+1) p
    let t := uxn.assignment n x y (traceFast cpu x w)
    ⟨y,Codec.encode label
      (Proof.Seed.Resident.commitAll H (uxn.accelerated n x y) label t rand)⟩

theorem resolves_masked (p : Coins) :
    Proof.Seed.Resolves H.bit ((raw execution uxn.argument).prove n x w p)
      (maskedReceipt H n x w p) := by
  simp only [maskedReceipt,raw]
  cases Interpreter.execute x w with
  | none => exact .pure H.bit none
  | some y =>
    simp only [Option.map_some,Codec.encode_eq,Processor.accelerated_eq,← trace_eq,
      Processor.argument,Family.argument,Processor.family,Processor.instanceAt,Engine.prove_eq]
    apply Proof.Seed.Resolves.map (f := fun t => some (Proof.Whole.receipt x (y,t)))
    exact Proof.Seed.Resident.resolve_commitAll H _ _ _ _

def maskedSystem (oracle : Oracle) : System where
  prove n x w c := maskedReceipt (.single oracle) n x w
    (c ∘ Proof.Executable.Request.position ⟨n,x,w⟩)
  verify := Proof.Seed.verify (.single oracle)

theorem linked (P : Protocol) (eq : P.system = Proof.Universal.system execution uxn.argument) :
    maskedSystem = evaluate P := by
  funext oracle
  refine congrArg₂ System.mk ?_ ?_
  · funext n x w c
    have h := Proof.Seed.resolve_tree oracle _ (P.prove_read n x w c)
    have same : (P.prove n x w c).run Proof.Oracles.reference = P.system.prove n x w c :=
      funext (P.prove_eq n x w c)
    rw [same,eq] at h
    exact (resolves_masked (.single oracle) n x w (c ∘ Proof.Executable.Request.position ⟨n,x,w⟩)).unique h
  · funext n x z
    have h := (Proof.Seed.resolve_tree oracle _ (P.verify_read n x z)).matches
    have same : (fun g => ((P.verify n x z).run Proof.Oracles.reference g).1) =
        P.system.verify n x z := funext (P.verify_eq n x z)
    rw [same,eq] at h
    exact (Proof.Seed.matches_verify (.single oracle) n x z).unique h

end Uxn.ZK.Transparent

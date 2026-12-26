import ZKVM.Proof.Universal.General
import ZKVM.Proof.Universal.Fast
import ZKVM.Proof.Universal.Codec.Encode
import ZKVM.Proof.Universal.Paged.Main
import ZKVM.Proof.Universal.Scale.Entropy
import ZKVM.Proof.Universal.Scale.Run

/-! One execution path for arbitrary machine coins and packed random bytes.
It retains the paged journal for subsequent calls to the verifier. -/
namespace Uxn.ZK.Proof.Universal.Scale

def paged : Store Paged.State :=
  ⟨Paged.State.oracle,Paged.start,Paged.start_eq,Paged.digest,Paged.digest_eq,
    Paged.refresh,Paged.refresh_eq⟩

variable (n : Nat) (x : PublicInput)

def drawCount (y : PublicOutput) : Nat :=
  let h := Limits.depth n x
  Circuit.tapeLength n (uxn.cap n x y) h (uxn.width n x y) 14 (h+1)

private def certify (y : PublicOutput) (w : Stdin) (a : Source) : StateM Paged.State Codec.Bundle :=
  let h := Limits.depth n x
  let r := random n (uxn.cap n x y) h (uxn.width n x y) 14 (h+1) ⟨n,x,w⟩ a
  run paged (Protocol.statement (x,y)) (uxn.accelerated n x y) r
    (uxn.assignment n x y (traceFast cpu x w))

private theorem certify_eq (y : PublicOutput) (w : Stdin) (a : Source) (g : Oracle) :
    let z := certify n x y w a (Paged.start g)
    (z.1.expand,z.2.oracle) = uxn.argument.send n x y (execution.trace x w)
      (a.coins ⟨n,x,w⟩ ∘ Executable.Request.position ⟨n,x,w⟩) g := by
  change let z := certify n x y w a (Paged.start g)
         (z.1.expand,paged.oracle z.2) = _
  dsimp only [certify]
  erw [run_eq paged (Protocol.statement (x,y)) (uxn.accelerated n x y) _ _ _ (Stream.start g) (Paged.start_eq g),Streaming.run_eq]
  simp only [Streaming.observe,Processor.accelerated_eq,random_eq,← trace_eq,
    Processor.argument,Family.argument,Processor.family,Processor.instanceAt,Engine.prove]
  rfl

def issue (w : Stdin) (a : Source) (g : Oracle) : Option Receipt × Paged.State :=
  match Interpreter.execute x w with
  | none => (none,Paged.start g)
  | some y =>
    let z := certify n x y w a (Paged.start g)
    (some ⟨y,Codec.encode (Protocol.statement (x,y)) z.1⟩,z.2)

theorem issue_correct (w : Stdin) (a : Source) (g : Oracle) :
    let z := issue n x w a g
    (z.1,z.2.oracle) = (system execution uxn.argument).prove n x w (a.coins ⟨n,x,w⟩) g := by
  simp only [issue,system,Executable.Producer.prove,raw]
  cases Interpreter.execute x w with
  | none => simp only [Paged.start_eq]
  | some y =>
    simp only [Whole.receipt,Codec.encode_eq,← certify_eq]

end Uxn.ZK.Proof.Universal.Scale

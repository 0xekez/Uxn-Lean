import ZKVM.Proof.Universal.Checker.Cap
import ZKVM.Proof.OracleChecker.Verifier

/-!
Compile the verifier for a family. The machine accepts every receipt
encoding as input, authenticates its supplied Merkle paths and computes
the same byte cap even on malformed data. Shape parameters may be
computed by streaming the public statement.
-/
namespace Uxn.ZK.Proof.Universal
open Compiler Compute Uxn.ZK.Proof.Stream Sources Code

def ChecksBytes {W : Type} (a : Argument W) := ∃ p d, ∀ n x z g,
  Returns p .readOnly (bits (n,x,z)) (fun _ => false) g (verifierTime d n x z)
    (some [check a n x z g],(receive a n x z g).2)

variable {W : Type} {front : Front W}

namespace Family
variable (f : Family front)

/-- Each dimension is small enough for a unary counter. The input and
output may be streamed in full to compute those counters. -/
def Shape := ∀ {I : Type} {e : Source I} {n : I → Nat}
    {x : I → PublicInput} {y : I → PublicOutput},
    Header e n x → Stream.Produces e (fun i => bits (y i)) →
    Counter e (fun i => (f.task (n i) (x i) (y i)).capacity) ∧
    Counter e (fun i => (f.task (n i) (x i) (y i)).height) ∧
    Counter e (fun i => (f.task (n i) (x i) (y i)).base) ∧
    Counter e (fun i => (f.task (n i) (x i) (y i)).aux) ∧
    Counter e (fun i => (f.task (n i) (x i) (y i)).slots)

variable {f}

theorem Shape.counts {I : Type} {e : Source I} {n : I → Nat} {u : Env I}
    {x : I → PublicInput} {y : I → PublicOutput}
    (shape : f.Shape) (h : Header e n x) (out : Stream.Produces e (fun i => bits (y i)))
    (p : Params e u) :
    ∃ v, Params e v ∧ Compute.Access u v id ∧ Count v n ∧
      Count v (fun i => (f.task (n i) (x i) (y i)).capacity) ∧
      Count v (fun i => (f.task (n i) (x i) (y i)).height) ∧
      Count v (fun i => (f.task (n i) (x i) (y i)).base) ∧
      Count v (fun i => (f.task (n i) (x i) (y i)).aux) ∧
      Count v (fun i => (f.task (n i) (x i) (y i)).slots) := by
  obtain ⟨c,d,k,l,s⟩ := shape (y := y) h out
  obtain ⟨_,p₁,x₁,num⟩ := p.more h.security
  obtain ⟨_,p₂,x₂,cap⟩ := p₁.more c
  obtain ⟨_,p₃,x₃,ht⟩ := p₂.more d
  obtain ⟨_,p₄,x₄,base⟩ := p₃.more k
  obtain ⟨_,p₅,x₅,aux⟩ := p₄.more l
  obtain ⟨_,p₆,x₆,places⟩ := p₅.more s
  have a := x₅.trans x₆
  have b := x₄.trans a
  have c := x₃.trans b
  have d := x₂.trans c
  exact ⟨_,p₆,x₁.trans d,num.pull d,cap.pull c,ht.pull b,base.pull a,aux.pull x₆,places⟩

theorem Shape.bound {I : Type} {e : Source I} {n : I → Nat}
    {x : I → PublicInput} {y : I → PublicOutput}
    (shape : f.Shape) (h : Header e n x) (out : Stream.Produces e (fun i => bits (y i))) :
    Counter e (fun i => (f.task (n i) (x i) (y i)).circuit.cap) := by
  obtain ⟨_,p,_,num,cap,ht,k,l,s⟩ := shape.counts (y := y) h out (Params.empty _)
  exact p.counter (Checker.cap num cap ht k l s)

open Verification

theorem checkBytes (sim : Simulation) (shape : f.Shape)
    (test : Checking.ComputesTest (f.argument sim).tests) :
    ChecksBytes (f.argument sim) := by
  refine controller (verdict := fun i => check (f.argument sim) i.n i.input i.receipt i.oracle)
    (after := fun i => (receive (f.argument sim) i.n i.input i.receipt i.oracle).2) ?_
  obtain ⟨h,out,data⟩ := parsed
  obtain ⟨_,q,_,bytes⟩ := (Params.empty _).extend data short
  have checked := Checking.checkBytes test Verification.oracle h
    (y := Verification.output) out q (b := proof) bytes
  obtain ⟨_,sub,l,num⟩ := q.more (shape.bound h (y := Verification.output) out)
  have size : Flag source (fun i => decide (i.proof.size ≤
      (f.task i.n i.input i.output).circuit.cap)) := by
    refine (sub.get ((bytes.pull l).length.le (((Count.const _ 9).mul num).succ))).congr ?_
    intro i
    simp only [id_eq,array_size,List.cons.injEq,and_true]
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; omega)
  exact checked.map (fun _ link accept => Flag.binary accept (size.pull link) (· && ·))

end Family
end Uxn.ZK.Proof.Universal

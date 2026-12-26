import ZKVM.Proof.Duration.Start

/-! Recover the live host, startup writes and remaining steps after a successful reset. -/
namespace Uxn.ZK.Proof.Sources
open Compiler Compute Uxn.ZK.Proof.Stream

variable {I : Type} {e : Source I} {n : I → Nat} {x : I → PublicInput}
  {p : I → Global.Start}

def resume (c : Interpreter.Cursor) : Global.State :=
  match Interpreter.residual c with
  | some s => .live s false
  | none => .stopped 0

structure Started (e : Source I) (p : I → Global.Start) : Prop where
  state : Stream.Produces e (fun i => Register.state.put (.live (p i).host false))
  events : Circuits.Writes e (fun i => (p i).writes)

theorem Header.started (a : Header e n x) (h : ∀ i, Global.start (x i) = some (p i)) :
    Started e p := by
  have fit := fun i => start_fit (h i)
  have eq := fun i => start_fields (h i) (fit i)
  have data := annotations a fit
  constructor
  · refine (Register.cursor.compute (x := fun i => (observed (x i) (fit i)).1) data.2.2
      (fun c => Register.state.put (resume c))).congr ?_
    intro i
    simp only [resume,(eq i).1]
  · have log : Stream.Produces e (fun i => marked (before (x i) (fit i))) := data.2.1
    exact log.congr (fun i => congrArg marked (eq i).2.2.symm)

theorem Header.remaining (a : Header e n x) (h : ∀ i, Global.start (x i) = some (p i))
    (steps : Stream.Produces e (fun i => unary (x i).steps)) :
    Stream.Produces e (fun i => unary (p i).ticks) := by
  have fit := fun i => start_fit (h i)
  exact ((annotations a fit).1.spend steps).2.congr fun i => by rw [(start_fields (h i) (fit i)).2.1]

theorem Header.unarySteps (a : Header e n x)
    (total : Fits e.toClock (fun i => (x i).steps)) :
    Stream.Produces e (fun i => unary (x i).steps) := by
  refine a.log.iterate (fun _ k => unary (2^k)) (Stream.Produces.const _ (unary 1))
    ⟨_,total,fun i k le => ?_⟩ ?_
  · rw [unary_length]
    exact Nat.pow_le_pow_right (by decide) le
  intro J v g t _ _ _ state
  exact (state.append state).congr fun i => by rw [Nat.pow_succ,Nat.mul_two,unary_add]

end Uxn.ZK.Proof.Sources

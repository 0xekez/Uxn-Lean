import ZKVM.Proof.Compute.Branch

/-! Elementary bit operations on polynomial-size data. -/
namespace Uxn.ZK.Proof.Compute
open Compiler

variable {I : Type} {e : Env I} {x : I → Bits} {b c : I → Bool}

private def discard : Option Bool → Routine Unit
  | none => Routine.put false
  | some _ => Routine.give ()

theorem Computes.tail (a : Computes e x) : Computes e (fun i => (x i).tail) := by
  refine a.apply (Routine.choose discard) (Poly.const 3) ?_
  intro i
  cases x i with
  | nil =>
    exact Routine.choose_nil (f := discard) (n := 1)
      (fun i k w => Routine.put_bit i k w false)
  | cons b x =>
    exact Routine.choose_bit (f := discard) (b := b) (n := 1)
      (fun _ _ _ => Routine.given _ ())

private def inspect (f : Option Bool → Bool) : Option Bool → Routine Unit
  | none => Routine.push (frame [f none])
  | some b => Routine.constant [f (some b)]

private def cost : Bits → Nat
  | [] => 2+4
  | _::x => 2+(3*x.length+3+4)

theorem Computes.head (a : Computes e x) (f : Option Bool → Bool) :
    Bit e (fun i => f (x i).head?) := by
  have poly : Poly e.scale (fun i => cost (x i)) := by
    refine (((Poly.const 3).mul a.small).add (Poly.const 9)).mono ?_
    intro i
    cases x i <;> simp only [cost,List.length_cons,List.length_nil] <;> omega
  refine a.apply (Routine.choose (inspect f)) poly ?_
  intro i
  change (Routine.choose (inspect f)).Carries (frame (x i)) (cost (x i))
    (frame [f (x i).head?])
  cases x i with
  | nil =>
    exact Routine.choose_nil (f := inspect f) (n := 4)
      (fun i k w => Routine.pushed i k w (frame [f none]))
  | cons b x =>
    exact Routine.choose_bit (f := inspect f) (b := b)
      (Routine.constant_cost x [f (some b)])

theorem Computes.empty (a : Computes e x) : Bit e (fun i => (x i).isEmpty) :=
  (a.head Option.isNone).congr fun i => by dsimp only; cases x i <;> rfl

theorem Computes.flag (a : Computes e (fun i => b i :: x i)) : Bit e b :=
  a.head (fun z => z.getD false)

theorem Computes.cons (a : Computes e x) (z : Bool) : Computes e (fun i => z::x i) :=
  a.apply (Routine.cons z) (Poly.const 2) fun i j k w => Routine.cons_bit j k w z (x i)

theorem Bit.cons (a : Bit e b) (v : Computes e x) : Computes e (fun i => b i :: x i) :=
  (a.ite (v.cons true) (v.cons false)).congr fun i => by cases b i <;> rfl

theorem Bit.const (e : Env I) (z : Bool) : Bit e (fun _ => z) := Computes.const e [z]

theorem Bit.unary (a : Bit e b) (f : Bool → Bool) : Bit e (fun i => f (b i)) :=
  a.head (fun z => f (z.getD false))

theorem Bit.binary (a : Bit e b) (d : Bit e c) (f : Bool → Bool → Bool) :
    Bit e (fun i => f (b i) (c i)) :=
  (a.ite (d.unary (f true)) (d.unary (f false))).congr fun i => by dsimp only; cases b i <;> rfl

end Uxn.ZK.Proof.Compute

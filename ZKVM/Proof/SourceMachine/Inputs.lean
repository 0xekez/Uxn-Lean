import ZKVM.Proof.SourceMachine.Code

/-! The three roles share the unary security parameter and public
invocation. Only a producer receives the unary execution bound. -/
namespace Uxn.ZK.Proof.Sources
open Compiler Compute Uxn.ZK.Proof.Stream Code
variable {I J : Type} {e : Source I} {n : I → Nat} {x : I → PublicInput}
  {y : I → PublicOutput} {s : I → Bits}

theorem natural (num : Stream.Produces e (fun i => bits (n i))) :
    Stream.Produces e (fun i => unary (n i)) := by
  apply num.reverse.tail.reverse.congr
  intro i
  change ((unary (n i) ++ [false]).reverse.tail).reverse = _
  simp

structure Header (e : Source I) (n : I → Nat) (x : I → PublicInput) : Prop where
  security : Counter e n
  input : Stream.Produces e (fun i => bits (x i))
  log : Counter e (fun i => (x i).logSteps)

theorem header (data : Stream.Produces e (fun i => bits (n i) ++ (bits (x i) ++ s i)))
    (a : Poly e.scale n) (b : Poly e.scale (fun i => (x i).logSteps)) :
    Header e n x ∧ Stream.Produces e s := by
  have sec := Parses.nat.split (x := n) (s := fun i => bits (x i) ++ s i) data
  have body := Parse.input.split (x := x) (s := s) sec.second
  have stage := Parse.invocation.split (x := fun i => (x i).toInvocation)
    (s := fun i => bits (x i).logSteps) body.first
  exact ⟨⟨⟨a,natural sec.first⟩,body.first,⟨b,natural stage.second⟩⟩,body.second⟩

namespace Header

theorem pull {d : Source J} {g : J → I} (p : Header e n x) (l : Link e d g) :
    Header d (fun j => n (g j)) (fun j => x (g j)) :=
  ⟨p.security.pull l,p.input.pull l,p.log.pull l⟩

theorem program (p : Header e n x) :
    Stream.Produces e (fun i => pair (bits (x i).rom) (argv (x i).args)) := by
  have h := Parse.invocation.split (x := fun i => (x i).toInvocation)
    (s := fun i => bits (x i).logSteps) p.input
  exact Parse.array.split (x := fun i => (x i).rom) (s := fun i => argv (x i).args) h.first

theorem rom (p : Header e n x) : Stream.Produces e (fun i => bits (x i).rom) :=
  p.program.first

theorem arguments (p : Header e n x) :
    Stream.Produces e (fun i => pack (events (x i).args) token) :=
  Parse.events.read (x := fun i => (x i).args) p.program.second

theorem label (p : Header e n x) (out : Stream.Produces e (fun i => bits (y i))) :
    Stream.Produces e (fun i => Protocol.statement (x i,y i)) :=
  p.input.append (out.append (Stream.Produces.const e (bits ByteArray.empty)))

theorem params (p : Header e n x) :
    ∃ u, Params e u ∧ Count u n ∧ Count u (fun i => (x i).logSteps) := by
  obtain ⟨u,q,c⟩ := p.security.params
  obtain ⟨v,r,l,b⟩ := q.extend p.log.read (by simpa using p.log.poly)
  exact ⟨v,r,c.pull l,b⟩

end Header

theorem output (data : Stream.Produces e (fun i => bits (y i))) :
    Circuits.Writes e (fun i => (y i).writes) ∧
    Stream.Produces e (fun i => exit (y i).exitCode) := by
  have h := Parse.log.split (x := fun i => (y i).writes)
    (s := fun i => exit (y i).exitCode) data
  exact ⟨Parse.channels.read (x := fun i => (y i).writes) h.first,h.second⟩

end Uxn.ZK.Proof.Sources

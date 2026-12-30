import ZKVM.Proof.Oracles.Basic

/-! Reify the bounded machines from ZK.lean as finite adaptive trees.
Clients never see service state. Illegal programming fails before a call. -/
namespace Uxn.ZK.Proof.Oracles
open Uxn.ZK.Proof.Cost Code

def steps (M : Machine) (access : Access) :
    Nat → Fin M.states → (Cost.Stack → Bits) → Coins → Tree (Option Bits)
  | 0, _, _, _ => .done none
  | t+1, q, s, r =>
    match M.step q (fun i => (s i).head?) (r 0) with
    | .halt => .done (some (s .io))
    | .move next change =>
      steps M access t next (fun i => edit (change i) (s i)) (r ∘ Nat.succ)
    | .query next p =>
      if access = .readOnly ∧ p.isSome then .done none
      else .ask (s .key) p fun b =>
        steps M access t (next b) (fun | .key => [] | i => s i) (r ∘ Nat.succ)

theorem steps_eq (M : Machine) (a : Access) (t q s r) (g : Oracle) :
    (steps M a t q s r).run reference g = M.run a t q s r g := by
  induction t generalizing q s r g with
  | zero => rfl
  | succ t ih =>
    simp only [steps,Machine.run]
    cases M.step q (fun i => (s i).head?) (r 0) with
    | halt => rfl
    | move => exact ih ..
    | query next p =>
      by_cases bad : a = .readOnly ∧ p.isSome
      · simp only [if_pos bad]; rfl
      · simp only [if_neg bad,Tree.run]; exact ih ..

theorem steps_read (M : Machine) (t q s r) :
    (steps M .readOnly t q s r).ReadOnly := by
  induction t generalizing q s r with
  | zero => exact .done _
  | succ t ih =>
    rw [steps]
    cases M.step q (fun i => (s i).head?) (r 0) with
    | halt => exact .done _
    | move => exact ih ..
    | query next p =>
      cases p with
      | some => exact .done _
      | none => exact .ask _ fun _ => ih ..

def exec (M : Machine) (a : Access) (t : Nat) (x : Bits) :=
  steps M a t M.start (fun | .io => x | _ => [])

def ppt (A : PPT) (a : Access) (x : Bits) :=
  exec A.machine a ((x.length+2)^A.degree) x

theorem exec_eq (M : Machine) (a : Access) (t x r) (g : Oracle) :
    (exec M a t x r).run reference g = M.eval a t x r g := steps_eq ..

theorem ppt_eq (A : PPT) (a : Access) (x r) (g : Oracle) :
    (ppt A a x r).run reference g = A.eval a x r g := steps_eq ..

theorem ppt_read (A : PPT) (x r) : (ppt A .readOnly x r).ReadOnly := steps_read ..

/-- The exact witnesses required by Efficient. -/
structure Protocol where
  prover : Machine
  verifier : Machine
  degree : Nat

namespace Protocol
variable (P : Protocol)

noncomputable def system := System.ofMachines P.prover P.verifier P.degree

noncomputable def prove (n : Nat) (x : PublicInput) (w : Stdin) (r : Coins) :=
  (exec P.prover .readOnly (System.ofMachines.proverTicks P.degree n x w)
    (bits (n,x,w,x.steps)) r).bind fun msg => Tree.done (decode Receipt msg)

noncomputable def verify (n : Nat) (x : PublicInput) (z : Receipt) : Tree Bool :=
  if z.proofBytes.size ≤ System.ofMachines.overhead P.degree n x then
    (exec P.verifier .readOnly (System.ofMachines.verifierTicks P.degree n x z.output)
      (bits (n,x,z)) (fun _ => false)).bind fun msg => .done (msg == some [true])
  else .done false

theorem prove_eq (n x w r) (g : Oracle) :
    (P.prove n x w r).run reference g = P.system.prove n x w r g := by
  simp only [prove,Tree.run_bind,exec_eq]
  rfl

theorem verify_eq (n x z) (g : Oracle) :
    ((P.verify n x z).run reference g).1 = P.system.verify n x z g := by
  simp only [verify,system,System.ofMachines]
  split
  · simp only [Tree.run_bind,exec_eq]; rfl
  · rfl

theorem prove_read (n x w r) : (P.prove n x w r).ReadOnly :=
  (steps_read ..).bind fun _ => .done _

theorem verify_read (n x z) : (P.verify n x z).ReadOnly := by
  unfold verify
  split
  · exact (steps_read ..).bind fun _ => .done _
  · exact .done _

end Protocol

end Uxn.ZK.Proof.Oracles

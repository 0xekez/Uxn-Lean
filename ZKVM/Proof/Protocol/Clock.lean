import ZKVM.Proof.RO.Interaction

/-!
A forger can encode a huge time bound, but can write only one bit
per step. The verifier clock in the specification is polynomial in
the decoded message length and n, independently of 2^logSteps.
-/
namespace Uxn.ZK.Proof.Protocol
open Code (bits decode)
open Uxn.ZK.Proof.Cost
open System.ofMachines

private theorem grows (e : Edit) (bs : Bits) :
    (edit e bs).length ≤ bs.length + 1 := by
  cases e <;> simp [edit]
  omega

theorem output_limit (M : Machine) (ticks : Nat) (q : Fin M.states)
    (s : Cost.Stack → Bits) (c : Coins) (h : Oracle) {bs : Bits}
    (ok : (M.run .readOnly ticks q s c h).1 = some bs) : bs.length ≤ (s .io).length + ticks := by
  induction ticks generalizing q s c h with
  | zero => contradiction
  | succ t ih =>
    rw [Machine.run] at ok
    cases eq : M.step q (fun i => (s i).head?) (c 0) with
    | halt =>
      rw [eq] at ok
      cases ok
      exact Nat.le_add_right ..
    | move next change =>
      rw [eq] at ok
      have le := ih next (fun i => edit (change i) (s i)) (c ∘ Nat.succ) h ok
      have bound := grows (change .io) (s .io)
      omega
    | query next p =>
      rw [eq] at ok
      cases p with
      | some => contradiction
      | none =>
        let a := h.answer (s .key) none
        exact Nat.le_trans (ih (next a.1) (fun | .key => [] | i => s i) (c ∘ Nat.succ) a.2 ok)
          (Nat.add_le_add_left (Nat.le_succ _) _)

def ticks (a : Forger) (n : Nat) := ((bits n).length+2)^a.degree

def limit (a : Forger) (n : Nat) := (bits n).length + ticks a n

theorem ppt_limit (a : Forger) (n : Nat) (c : Coins) (h : Oracle) {bs : Bits}
    (ok : (a.eval .readOnly (bits n) c h).1 = some bs) : bs.length ≤ limit a n :=
  output_limit a.machine (ticks a n) a.machine.start (fun | .io => bits n | _ => []) c h ok

theorem decoded {α : Type} [Code α] {msg : Option Bits} {x : α}
    (ok : decode α msg = some x) : msg = some (bits x) := by
  cases msg with
  | none => contradiction
  | some bs =>
    rw [decode] at ok
    split at ok
    · next h => cases ok; exact congrArg some h.choose_spec.symm
    · contradiction

end Uxn.ZK.Proof.Protocol

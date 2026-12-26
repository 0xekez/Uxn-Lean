import ZKVM.Proof.RO.Interaction

/-!
A forger can encode a huge time bound, but can write only one bit
per step. The verifier clock in the specification is polynomial in
the decoded message length and n, independently of 2^logSteps.
-/
namespace Uxn.ZK.Proof.Protocol
open Code (bits decode)
open Cost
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

theorem verifier_limit (degree n l : Nat) (x : PublicInput) (v : Receipt)
    (ok : (bits (x,v)).length ≤ l) :
    verifierTicks degree n x v.output ≤ (n+l+2)^(degree+2) := by
  change ((bits x ++ (bits v.output ++ bits v.proofBytes)) : Bits).length ≤ l at ok
  simp only [List.length_append] at ok
  have log : x.logSteps ≤ (bits x).length := by
    change x.logSteps ≤ (bits x.toInvocation ++ (List.replicate x.logSteps true ++ [false])).length
    simp
    omega
  rw [verifierTicks,overhead,@Nat.pow_succ' (n+l+2) (degree+1)]
  apply Nat.mul_le_mul
  · change (bits x ++ bits v.output).length + 1 ≤ _
    rw [List.length_append]
    omega
  · exact Nat.pow_le_pow_left (by omega) _

def budget (a : Forger) (degree n : Nat) :=
  ticks a n + (n + limit a n + 2)^(degree+2)

def exponent (a : Forger) (degree : Nat) := (2*a.degree+2)*(degree+2)+1

theorem polynomial (a : Forger) (degree n : Nat) (large : 8 ≤ n) :
    budget a degree n ≤ n^(exponent a degree) := by
  have len : (bits n).length = n+1 := by
    change (List.replicate n true ++ [false]).length = n+1
    simp
  have clk : ticks a n ≤ n^(2*a.degree) := by
    rw [ticks,len,Nat.pow_mul]
    exact Nat.pow_le_pow_left (by nlinarith : n+1+2 ≤ n^2) _
  have base : n + limit a n + 2 ≤ n^(2*a.degree+2) := by
    rw [limit,len,Nat.pow_succ,Nat.pow_succ]
    have x := Nat.mul_le_mul_left (n^(2*a.degree)*n) large
    have y := Nat.mul_le_mul_left (n^(2*a.degree)) large
    have z : n ≤ n^(2*a.degree)*n := Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
    omega
  have vc := Nat.pow_le_pow_left base (degree+2)
  rw [← Nat.pow_mul] at vc
  have more : ticks a n ≤ n^((2*a.degree+2)*(degree+2)) :=
    clk.trans (Nat.pow_le_pow_right (by omega)
      ((show 2*a.degree ≤ 2*a.degree+2 by omega).trans (Nat.le_mul_of_pos_right _ (by omega))))
  rw [budget,exponent,Nat.pow_succ]
  refine (Nat.add_le_add more vc).trans ?_
  rw [← Nat.mul_two]
  exact Nat.mul_le_mul_left _ (by omega)

end Uxn.ZK.Proof.Protocol

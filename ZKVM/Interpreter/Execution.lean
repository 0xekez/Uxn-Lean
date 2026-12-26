import ZKVM.Interpreter.Host

/-!
A segment of height k accounts for exactly 2^k ticks. The tick that observes
termination fixes the exit status. Subsequent padding ticks emit no writes.
The private midpoint of a join includes the remaining stdin, so each byte
is consumed at most once even when an input action straddles two segments.
-/

namespace Uxn.ZK.Interpreter

inductive Configuration
  | running (s : Host.State) (w : Stdin)
  | halted (status : UInt32)

abbrev Fragment := Configuration × List Host.Write

/-- One closed-host tick, including the observation of termination. The
    specialized instruction dispatch is justified by `fastNext_eq`. -/
def step : Configuration → Fragment
  | .halted c => (.halted c, [])
  | .running s w =>
    match fastNext s with
    | none => (.halted s.exitCode, [])
    | some (.step t) => (.running t w, [])
    | some (.input k) => (.running (k w.head?) w.tail, [])
    | some (.output b t) => (.running t w, [b])
    | some (.readFile _ _ _ k) => (.running (k none) w, [])

def follow (left : Fragment) (right : Configuration → Fragment) : Fragment :=
  let endState := right left.1
  (endState.1, left.2 ++ endState.2)

/-- Balanced evaluation. A fully padded subtree takes constant time. -/
def eval : Nat → Configuration → Fragment
  | 0, q => step q
  | _ + 1, .halted c => (.halted c, [])
  | k + 1, .running s w => follow (eval k (.running s w)) (eval k)

@[simp] theorem eval_halted (k : Nat) (c : UInt32) :
    eval k (.halted c) = (.halted c, []) := by
  cases k <;> rfl

theorem eval_succ (k : Nat) (q : Configuration) :
    eval (k+1) q = follow (eval k q) (eval k) := by
  cases q with
  | running => rfl
  | halted => simp [follow]

/-- The unbalanced reference fold is only needed for the refinement proof. -/
private def ticks : Nat → Configuration → Fragment
  | 0, q => (q, [])
  | n+1, q => follow (step q) (ticks n)

private theorem ticks_add (m n : Nat) (q : Configuration) :
    ticks (m+n) q = follow (ticks m q) (ticks n) := by
  induction m generalizing q with
  | zero => simp [ticks, follow]
  | succ m ih => simp only [Nat.succ_add, ticks, follow, ih, List.append_assoc]

private theorem eval_eq_ticks (k : Nat) (q : Configuration) : eval k q = ticks (2^k) q := by
  induction k generalizing q with
  | zero => simp [eval, ticks, follow]
  | succ k ih =>
    rw [eval_succ, Nat.pow_succ, Nat.mul_two, ticks_add, ih, funext ih]

private theorem ticks_halted (n : Nat) (c : UInt32) :
    ticks n (.halted c) = (.halted c, []) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ticks, follow, step, ih]

private theorem ticks_iff (n : Nat) (s : Host.State) (w : Stdin)
    (ws : List Host.Write) (code : UInt32) :
    ticks n (.running s w) = (.halted code, ws) ↔ Finishes n s w ⟨ws, code⟩ := by
  induction n generalizing s w ws with
  | zero => simp [ticks, Finishes]
  | succ n ih =>
    rw [ticks, step, fastNext_eq, Finishes]
    cases h : s.next with
    | none => simp [follow, ticks_halted, eq_comm, and_comm]
    | some a =>
      cases a with
      | step | input | readFile => exact ih _ _ _
      | output b t =>
        simp only [follow, ← ih]
        cases ticks n (.running t w)
        simp [eq_comm]
        exact and_comm

theorem eval_iff (k : Nat) (s : Host.State) (w : Stdin)
    (ws : List Host.Write) (code : UInt32) :
    eval k (.running s w) = (.halted code, ws) ↔ Finishes (2^k) s w ⟨ws, code⟩ := by
  rw [eval_eq_ticks, ticks_iff]

/-- Return a public output exactly when the ROM fits and the host reaches
a terminal observation by the supplied deadline. -/
def execute (x : PublicInput) (w : Stdin) : Option PublicOutput :=
  if x.rom.size ≤ 0xff00 then
    match eval x.logSteps (.running (Host.initialState x.rom x.args) w) with
    | (.halted code, ws) => some ⟨ws, code⟩
    | (.running .., _) => none
  else none

theorem execute_iff (x : PublicInput) (w : Stdin) (y : PublicOutput) :
    execute x w = some y ↔ Executes x w y := by
  obtain ⟨ws, code⟩ := y
  simp only [execute, Executes, Produces, PublicInput.steps, ← eval_iff]
  split
  · rename_i h
    generalize eval _ _ = result
    obtain ⟨(_ | _), _⟩ := result <;> simp [h, and_comm]
  · rename_i h
    simp [h]

end Uxn.ZK.Interpreter

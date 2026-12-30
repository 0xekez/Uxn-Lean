import ZKVM.ZK

/-! Lazy sampling for the STARK reduction. The table records answers in order
of first use. Read-only machines reject programming instructions. Execution,
deadlines, encodings and coin tapes come from the public specification. -/
namespace Uxn.ZK.Proof
structure Oracle where
  tape : Coins
  table : List (Bits × Bool) := []

def Oracle.answer (h : Oracle) (key : Bits) (program : Option Bool) : Bool × Oracle :=
  match h.table.lookup key with
  | some b => (b, h)
  | none =>
    let b := program.getD (h.tape 0)
    (b, ⟨h.tape ∘ Nat.succ, (key, b) :: h.table⟩)

namespace Cost

inductive Edit
  | keep
  | pop
  | push (b : Bool)

def edit : Edit → Bits → Bits
  | .keep, s => s
  | .pop, s => s.tail
  | .push b, s => b :: s

inductive Stack
  /-- Holds the input at start and the output at halt. -/
  | io
  /-- Holds the oracle key and is cleared after each query. -/
  | key
  /-- Initially empty working storage. -/
  | work

inductive Instruction (Q : Type)
  | halt
  | move (next : Q) (change : Stack → Edit)
  | query (next : Bool → Q) (program : Option Bool := none)

structure Machine where
  states : Nat
  start : Fin states
  /-- Each step sees the current state, the top of each stack and a random bit. -/
  step : Fin states → (Stack → Option Bool) → Bool → Instruction (Fin states)

inductive Access
  | readOnly
  | simulation
  deriving DecidableEq

def Machine.run (M : Machine) (access : Access) :
    Nat → Fin M.states → (Stack → Bits) → Coins → Oracle → Option Bits × Oracle
  | 0, _, _, _, h => (none, h)
  | t + 1, q, s, r, h =>
    match M.step q (fun i => (s i).head?) (r 0) with
    | .halt => (some (s .io), h)
    | .move next change =>
      M.run access t next (fun i => edit (change i) (s i)) (r ∘ Nat.succ) h
    | .query next p =>
      if access = .readOnly ∧ p.isSome then (none, h)
      else
        let (b, h') := h.answer (s .key) p
        M.run access t (next b) (fun | .key => [] | i => s i) (r ∘ Nat.succ) h'

def Machine.eval (M : Machine) (access : Access) (ticks : Nat) (input : Bits) :=
  M.run access ticks M.start (fun | .io => input | _ => [])

structure PPT where
  machine : Machine
  degree : Nat

def PPT.eval (A : PPT) (access : Access) (input : Bits) :=
  A.machine.eval access ((input.length + 2) ^ A.degree) input

end Cost

/-! ## Games -/

open Code (bits decode)

structure System where
  prove : (security : Nat) → PublicInput → Stdin → Coins → Oracle → Option Receipt × Oracle
  verify : (security : Nat) → PublicInput → Receipt → Oracle → Bool

/-! ### Efficiency -/

noncomputable def System.ofMachines (prover verifier : Cost.Machine) (degree : Nat) : System where
  prove security x w coins h :=
    let (msg, h') := prover.eval .readOnly (proverTicks security x w)
      (bits (security, x, w, x.steps)) coins h
    (decode Receipt msg, h')
  verify security x receipt h :=
    if receipt.proofBytes.size ≤ overhead security x then
      (verifier.eval .readOnly (verifierTicks security x receipt.output)
        (bits (security, x, receipt)) (fun _ => false) h).1 == some [true]
    else false
where
  overhead (security : Nat) (x : PublicInput) : Nat :=
    (security + x.logSteps + 2) ^ (degree + 1)
  proverTicks (security : Nat) (x : PublicInput) (w : Stdin) : Nat :=
    ((bits (x, w)).length + x.steps + 1) * overhead security x
  verifierTicks (security : Nat) (x : PublicInput) (y : PublicOutput) : Nat :=
    ((bits (x, y)).length + 1) * overhead security x

/-! ### Completeness -/

def Complete (P : System) : Prop :=
  ∀ security (run : Run) coins h,
    let (msg, h') := P.prove security run.input run.stdin coins h
    ∃ receipt, msg = some receipt ∧ receipt.output = run.output ∧
      P.verify security run.input receipt h' = true

/-! ### Soundness -/

abbrev Forger := Cost.PPT

open Classical in
noncomputable def forgery (P : System) (forger : Forger) : Game :=
  fun security tape =>
    let (oracle, coins) := tape.split
    let (msg, h) := forger.eval .readOnly (bits security) coins { tape := oracle }
    match decode (PublicInput × Receipt) msg with
    | none => false
    | some (x, receipt) =>
      decide (P.verify security x receipt h = true ∧ ¬ ∃ w, Executes x w receipt.output)

/-! ### Zero knowledge -/

abbrev Simulator := Cost.PPT
abbrev Producer := (security : Nat) → Run → Coins → Oracle → Option Bits × Oracle

def real (P : System) : Producer :=
  fun security run coins h =>
    let (receipt, h') := P.prove security run.input run.stdin coins h
    (receipt.map bits, h')

def ideal (simulator : Simulator) : Producer :=
  fun security run coins h =>
    let (proof, h') := simulator.eval .simulation
      (bits (security, run.input, run.output, run.input.steps)) coins h
    (proof.map (bits run.output ++ ·), h')

end Uxn.ZK.Proof

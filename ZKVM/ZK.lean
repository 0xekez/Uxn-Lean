import Uxn.Host

namespace Uxn.ZK

/-!
## Machines

A proof is zero-knowledge w.r.t. a computationally bounded
adversary. A simple stack `Machine` is defined. A polynomial-time
machine (`PPT`) is defined. A computationally-bounded adversary is a
PPT.
-/

abbrev Bits := List Bool
abbrev Coins := Nat → Bool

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

def Coins.split (r : Coins) : Coins × Coins :=
  (fun i => r (2 * i), fun i => r (2 * i + 1))

abbrev Game := (security : Nat) → Coins → Bool

namespace Game

/--
(w.testBit n) is true iff the nth bit of w is 1.
([0, 2^m).map fun w => w.testBit) is, therefore, the set of functions from [m]→Bool
which for n>m always return false.
wins is the number of such functions `test` evaluates to true on.
-/
def wins (tapeBits : Nat) (test : Coins → Bool) : Nat :=
  (List.range (2 ^ tapeBits)).countP fun w => test w.testBit

/--
For randomized algorithms `a` and `b`, security parameter n, and
randomness r

  Advantage(r) = |P_r[A(n,r)=true]-P_r[B(n,r)=true]|

`a` and `b` are "close" if the advantage eventually becomes smaller
than every inverse polynomial.

  ∀ r, ∀ d, ∃ N, ∀ n ≥ N, Advantage(r) ≤ 1/n^d

In our context, a machine can take a bounded number of steps, call
it `m`. A step can read one value from r. Hence, there are 2^m
perceptualy-distinct values for `r`: `wins m (a n)` is the number
of which `a` returns true on. Hence,

  Advantage(r) = |(wins m (a n))/2^m - (wins m (b n))/2^m|

Rearanging this gives the formula below. ∃ K : Nat, ∀ m ≥ K asserts
there exists a safe value for the security parameter.
-/
def Close (a b : Game) : Prop :=
  ∀ d : Nat, ∃ minSecurity : Nat, ∀ security ≥ minSecurity,
    ∃ minBits : Nat, ∀ tapeBits ≥ minBits,
      Int.natAbs (wins tapeBits (a security) - wins tapeBits (b security)) * security ^ d
        ≤ 2 ^ tapeBits

end Game

/-! ## Interface

A public input is a program, arguments, and a bound on its
steps. Private inputs come from standard input.
 -/

structure Invocation where
  rom : ByteArray
  args : List String := []

structure PublicInput extends Invocation where
  logSteps : Nat

def PublicInput.steps (x : PublicInput) : Nat := 2 ^ x.logSteps

abbrev Stdin := List UInt8

structure PublicOutput where
  writes : List Host.Write
  exitCode : UInt32
  deriving DecidableEq, Repr

def Finishes : Nat → Host.State → Stdin → PublicOutput → Prop
  | 0, _, _, _ => False
  | n + 1, s, w, y =>
    match s.next with
    | none => y.writes = [] ∧ y.exitCode = s.exitCode
    | some (.step t) => Finishes n t w y
    | some (.input k) => Finishes n (k w.head?) w.tail y
    | some (.output b t) => ∃ rest, y.writes = b :: rest ∧ Finishes n t w { y with writes := rest }
    | some (.readFile _ _ _ k) => Finishes n (k none) w y

def Produces (fuel : Nat) (x : Invocation) (w : Stdin) (y : PublicOutput) : Prop :=
  x.rom.size ≤ 0xff00 ∧ Finishes fuel (Host.initialState x.rom x.args) w y

def Executes (x : PublicInput) (w : Stdin) (y : PublicOutput) : Prop :=
  Produces x.steps x.toInvocation w y

structure Run where
  input : PublicInput
  stdin : Stdin
  output : PublicOutput
  finished : Executes input stdin output

structure Receipt where
  output : PublicOutput
  proofBytes : ByteArray

/-! ## Encodings

Conversion between types and input to `Machine` (for example, `Nat →
List Bool`). Because encodings are input, these decide the
interpretation of Machine's algorithmic complexity.
-/

class Code (α : Type) where
  bits : α → Bits

namespace Code

instance : Code Nat := ⟨fun n => List.replicate n true ++ [false]⟩
instance : Code Bool := ⟨fun b => [b]⟩
instance {α β} [Code α] [Code β] : Code (α × β) :=
  ⟨fun (x, y) => bits x ++ bits y⟩

def listBits (encode : α → Bits) (xs : List α) : Bits :=
  bits xs.length ++ xs.flatMap encode

def wordBits (x : BitVec n) : Bits := (List.range n).map x.getLsbD

def writeBits : Host.Write → Bits
  | .stdout b => false :: wordBits b.toBitVec
  | .stderr b => true :: wordBits b.toBitVec

instance : Code Stdin := ⟨listBits (fun b => wordBits b.toBitVec)⟩
instance : Code ByteArray := ⟨fun b => bits b.data.toList⟩

instance : Code Invocation := ⟨fun x => bits x.rom ++ listBits (fun s => bits s.toUTF8) x.args⟩
instance : Code PublicInput := ⟨fun x => bits (x.toInvocation, x.logSteps)⟩
instance : Code PublicOutput := ⟨fun y =>
  listBits writeBits y.writes ++ wordBits y.exitCode.toBitVec⟩

instance : Code Run := ⟨fun r => bits (r.input, r.stdin, r.input.steps, r.output)⟩
instance : Code Receipt := ⟨fun r => bits (r.output, r.proofBytes)⟩

open Classical in
noncomputable def decode (α : Type) [Code α] : Option Bits → Option α
  | none => none
  | some bs => if h : ∃ a : α, bits a = bs then some h.choose else none

end Code

/-! ## ZKVM -/

open Code (bits decode)
open Game (Close)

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

def Efficient (P : System) : Prop :=
  ∃ (prover verifier : Cost.Machine) (degree : Nat),
    System.ofMachines prover verifier degree = P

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

def Sound (P : System) : Prop :=
  ∀ forger : Forger, Close (forgery P forger) (fun _ _ => false)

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

noncomputable def distinguish (choose observe : Cost.PPT) (produce : Producer) : Game :=
  fun security tape =>
    let (first, second) := tape.split
    let (oracle, chooserCoins) := first.split
    let (producerCoins, observerCoins) := second.split
    let (msg, h) := choose.eval .readOnly (bits security) chooserCoins { tape := oracle }
    match decode (Run × ByteArray) msg with
    | none => false
    | some (run, saved) =>
      match produce security run producerCoins h with
      | (none, _) => false
      | (some receiptBits, h') =>
        (observe.eval .readOnly (bits (security, run.input, saved) ++ receiptBits)
          observerCoins h').1 == some [true]

/--
The programmable random oracle model is used. See,

[1] Chiesa and Orrù, “A Fiat–Shamir Transformation From Duplex Sponges”
    (2025), Definition 7.4. https://eprint.iacr.org/2025/536

[2] Ganesh et al., “Fiat-Shamir Bulletproofs are Non-Malleable (in the
    Random Oracle Model)” (2023), §2.6. https://eprint.iacr.org/2023/147

[3] Bernhard, Fischlin, and Warinschi, “Adaptive proofs of knowledge in the
    random oracle model” (2016), Definition 2. https://doi.org/10.1049/iet-ifs.2015.0506
-/
def ZeroKnowledge (P : System) : Prop :=
  ∃ simulator : Simulator, ∀ choose observe : Cost.PPT,
    Close (distinguish choose observe (real P))
          (distinguish choose observe (ideal simulator))

/-! ### Secure implementations -/

structure Secure (P : System) : Prop where
  efficient : Efficient P
  complete : Complete P
  sound : Sound P
  zeroKnowledge : ZeroKnowledge P

abbrev Impl := { P : System // Secure P }

end Uxn.ZK

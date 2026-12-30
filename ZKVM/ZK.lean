import Uxn.Host

namespace Uxn.ZK

abbrev Bits := List Bool
abbrev Coins := Nat → Bool
abbrev Oracle := Bits → Bool

abbrev Query (m : Type → Type) := Bits → Option Bool → m Bool

def Oracle.read (H : Oracle) : Query Option := fun key _ => some (H key)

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
  | io
  | aux
  | work

inductive Instruction (Q : Type)
  | halt
  | move (next : Q) (change : Stack → Edit)
  | query (next : Bool → Q) (program : Option Bool := none)

structure Machine where
  states : Nat
  start : Fin states
  step : Fin states → (Stack → Option Bool) → Bool → Instruction (Fin states)

variable {m : Type → Type} [Monad m] [MonadLiftT Option m]

def Machine.run (M : Machine) (ask : Query m) :
    Nat → Fin M.states → (Stack → Bits) → Coins → m Bits
  | 0, _, _, _ => liftM none
  | t + 1, q, s, r =>
    match M.step q (fun i => (s i).head?) (r 0) with
    | .halt => pure (s .io)
    | .move next change =>
      M.run ask t next (fun i => edit (change i) (s i)) (r ∘ Nat.succ)
    | .query next p => do
      M.run ask t (next (← ask (s .aux) p))
        (fun | .aux => [] | i => s i) (r ∘ Nat.succ)

def Machine.eval (M : Machine) (ask : Query m) (ticks : Nat) (input : Bits) :=
  M.run ask ticks M.start (fun | .io => input | _ => [])

structure PPT where
  machine : Machine
  degree : Nat

def PPT.eval (A : PPT) (ask : Query m) (input : Bits) :=
  A.machine.eval ask ((input.length + 2) ^ A.degree) input

end Cost

def Coins.split (r : Coins) : Coins × Coins :=
  (fun i => r (2 * i), fun i => r (2 * i + 1))

abbrev Game := (security : Nat) → Coins → Bool

namespace Game

def withOracle (play : Oracle → Game) : Game :=
  fun n tape =>
    let (oracle, coins) := tape.split
    play (oracle ∘ keyIndex) n coins
where
  keyIndex (key : Bits) := key.foldr (fun b i => 2 * i + 1 + b.toNat) 0

def wins (tapeBits : Nat) (test : Coins → Bool) : Nat :=
  (List.range (2 ^ tapeBits)).countP fun w => test w.testBit

def Close (a b : Game) : Prop :=
  ∀ d : Nat, Eventually fun security => Eventually fun tapeBits =>
    Int.natAbs (wins tapeBits (a security) - wins tapeBits (b security)) * security ^ d
      ≤ 2 ^ tapeBits
where
  Eventually (p : Nat → Prop) : Prop := ∃ k, ∀ i ≥ k, p i

end Game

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

open Code (bits decode)
open Game (Close)

structure System where
  prove : (security : Nat) → PublicInput → Stdin → Coins → Option Receipt
  verify : (security : Nat) → PublicInput → Receipt → Bool

def Efficient (system : Oracle → System) : Prop :=
  ∃ (prover verifier : Cost.Machine) (degree : Nat),
    ∀ H security (x : PublicInput),
      let P := system H
      let overhead := (security + x.logSteps + 2) ^ (degree + 1)

      (∀ (w : Stdin) coins,
        let ticks := ((bits (x, w)).length + x.steps + 1) * overhead
        P.prove security x w coins =
          decode Receipt (prover.eval H.read ticks
            (bits (security, x, w, x.steps)) coins)) ∧

      ∀ receipt : Receipt,
        let ticks := ((bits (x, receipt.output)).length + 1) * overhead
        P.verify security x receipt =
          if receipt.proofBytes.size ≤ overhead then
            verifier.eval H.read ticks (bits (security, x, receipt))
              (fun _ => false) == some [true]
          else false

def Complete (P : System) : Prop :=
  ∀ security (run : Run) coins,
    ∃ receipt,
      P.prove security run.input run.stdin coins = some receipt ∧
      receipt.output = run.output ∧
      P.verify security run.input receipt = true

abbrev Forger := Cost.PPT

open Classical in
noncomputable def forgery (P : Oracle → System) (forger : Forger) : Game :=
  Game.withOracle fun H n coins =>
    match decode (PublicInput × Receipt)
        (forger.eval H.read (bits n) coins) with
    | none => false
    | some (x, receipt) =>
      decide ((P H).verify n x receipt = true ∧
        ¬ ∃ w, Executes x w receipt.output)

def Sound (P : Oracle → System) : Prop :=
  ∀ forger : Forger, Close (forgery P forger) (fun _ _ => false)

abbrev Simulator := Cost.PPT

abbrev Session := StateT (Bits → Option Bool) Option

def Oracle.answer (H : Oracle) : Query Session :=
  fun key program answers =>
    match answers key with
    | some b => some (b, answers)
    | none =>
      let b := program.getD (H key)
      some (b, fun k => if k == key then some b else answers k)

noncomputable def distinguish {m : Type → Type} [Monad m] [MonadLiftT Option m]
    (A : Cost.PPT) (n : Nat) (coins : Coins) (ask : Query m)
    (produce : Run → Coins → m Bits) : m Bool :=
  let bound := (n + 2) ^ A.degree
  let rec play : Nat → Bits → m Bool
    | 0, _ => liftM none
    | t + 1, input => do
      let (playerCoins, proofCoins) :=
        Coins.split (fun i => coins (i * bound + t))
      match ← A.machine.eval (fun key _ => ask key none)
          bound input playerCoins with
      | [guess] => return guess
      | request =>
        (guard (request.length ≤ bound) : Option Unit)
        let (run, saved) ← decode (Run × ByteArray) (some request)
        play t (bits saved ++ (← produce run proofCoins))
  play bound (bits n)

noncomputable def real (P : Oracle → System) (A : Cost.PPT) : Game :=
  Game.withOracle fun H n coins =>
    (distinguish A n coins H.read fun run r =>
      bits <$> (P H).prove n run.input run.stdin r) == some true

noncomputable def ideal (S : Simulator) (A : Cost.PPT) : Game :=
  Game.withOracle fun H n coins =>
    (distinguish A n coins H.answer fun run r =>
      (bits run.output ++ ·) <$> S.eval H.answer
        (bits (n, run.input, run.output, run.input.steps)) r).run'
          (fun _ => none) == some true

def ZeroKnowledge (P : Oracle → System) : Prop :=
  ∃ S : Simulator, ∀ A : Cost.PPT, Close (real P A) (ideal S A)

structure Secure (P : Oracle → System) : Prop where
  efficient : Efficient P
  complete : ∀ H, Complete (P H)
  sound : Sound P
  zeroKnowledge : ZeroKnowledge P

abbrev Impl := { P : Oracle → System // Secure P }

end Uxn.ZK

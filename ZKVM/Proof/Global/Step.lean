import ZKVM.Interpreter.Finite

/-!
Project a closed host tick onto a fixed-size state, one optional
private byte and at most one public write. Only input actions consume
the byte. EOF is sticky. After the public argument callbacks, no
unbounded input or output suffix is part of the state.
-/
namespace Uxn.ZK.Proof.Global
open Interpreter (ResidualState)

inductive State where
  | live (host : ResidualState) (eof : Bool)
  | stopped (code : UInt32)
  deriving DecidableEq

abbrev Token := Option UInt8

structure Move where
  next : State
  write : Option Host.Write := none
  reads : Bool := false

def step : State → Token → Move
  | .stopped c, _ => {next := .stopped c}
  | .live s eof, u =>
    match h : s.val.next with
    | none => {next := .stopped s.val.exitCode}
    | some (.step t) => {next := .live ⟨t,s.property.step h⟩ eof}
    | some (.input k) =>
      let b := if eof then none else u
      {next := .live ⟨k b,s.property.input h b⟩ b.isNone, reads := true}
    | some (.output b t) => {next := .live ⟨t,s.property.output h⟩ eof, write := some b}
    | some (.readFile _ _ _ k) => {next := .live ⟨k none,s.property.readFile h⟩ eof}

def suffix (r : Move) (w : Stdin) := if r.reads then w.tail else w

def Meets (ticks : Nat) (q : State) (w : Stdin) (y : PublicOutput) : Prop :=
  match q with
  | .stopped c => y.writes = [] ∧ y.exitCode = c
  | .live s eof => (eof = true → w = []) ∧ Finishes ticks s.val w y

def emit (b : Option Host.Write) (y : PublicOutput) : PublicOutput :=
  {y with writes := b.toList ++ y.writes}

variable {q : State} {n : Nat} {w : Stdin} {y : PublicOutput}

theorem advance (h : Meets (n+1) q w y) :
    let r := step q w.head?
    ∃ rest, y = emit r.write rest ∧ Meets n r.next (suffix r w) rest := by
  cases q with
  | stopped c => exact ⟨y,rfl,h⟩
  | live s eof =>
    obtain ⟨allow,h⟩ := h
    rw [Finishes] at h
    rw [step]
    split
    · next eq => rw [eq] at h; exact ⟨y,rfl,h⟩
    · next t eq => rw [eq] at h; exact ⟨y,rfl,allow,h⟩
    · next k eq =>
      rw [eq] at h
      cases eof with
      | true =>
        have empty := allow rfl
        subst w
        exact ⟨y,rfl,fun _ => rfl,h⟩
      | false =>
        cases w with
        | nil => exact ⟨y,rfl,fun _ => rfl,h⟩
        | cons => exact ⟨y,rfl,by nofun,h⟩
    · next b t eq =>
      rw [eq] at h
      obtain ⟨xs,e,r⟩ := h
      exact ⟨{y with writes := xs},by simp [emit,← e],allow,r⟩
    · next _ _ _ k eq => rw [eq] at h; exact ⟨y,rfl,allow,h⟩

/-- Reconstruct stdin backwards, supplying a byte precisely at a read.
In particular the tail of a stream after its first EOF must be empty. -/
theorem prepend (u : Token) (h : Meets n (step q u).next w y) :
    ∃ input, Meets (n+1) q input (emit (step q u).write y) := by
  cases q with
  | stopped c => exact ⟨[],h⟩
  | live s eof =>
    revert h
    rw [step]
    split <;> intro h
    · next eq => exact ⟨[],fun _ => rfl,by rw [Finishes,eq]; exact h⟩
    · next t eq =>
      obtain ⟨allow,rest⟩ := h
      exact ⟨w,allow,by change Finishes _ _ _ y; rw [Finishes,eq]; exact rest⟩
    · next k eq =>
      cases eof with
      | true =>
        obtain ⟨allow,rest⟩ := h
        have empty := allow rfl
        subst w
        exact ⟨[],fun _ => rfl,by change Finishes _ _ _ y; rw [Finishes,eq]; exact rest⟩
      | false =>
        cases u with
        | none =>
          obtain ⟨allow,rest⟩ := h
          have empty := allow rfl
          subst w
          exact ⟨[],by nofun,by change Finishes _ _ _ y; rw [Finishes,eq]; exact rest⟩
        | some b =>
          obtain ⟨_,rest⟩ := h
          exact ⟨b::w,by nofun,by change Finishes _ _ _ y; rw [Finishes,eq]; exact rest⟩
    · next b t eq =>
      obtain ⟨allow,rest⟩ := h
      exact ⟨w,allow,by change Finishes _ _ _ (emit (some b) y); rw [Finishes,eq]; exact ⟨y.writes,rfl,rest⟩⟩
    · next _ _ _ k eq =>
      obtain ⟨allow,rest⟩ := h
      exact ⟨w,allow,by change Finishes _ _ _ y; rw [Finishes,eq]; exact rest⟩

end Uxn.ZK.Proof.Global

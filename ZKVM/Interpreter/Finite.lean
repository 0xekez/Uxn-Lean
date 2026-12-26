import ZKVM.ZK
import Mathlib.Data.Finite.Prod
import Mathlib.SetTheory.Cardinal.NatCard

/-!
The machine has fixed-width memory. In the closed host, the only unbounded
part of a state is the argument stream in its control. That stream is gone
by the time stdin can be read.
-/

namespace Uxn.ZK.Interpreter

def Closed (s : Host.State) : Prop :=
  s.fuel = none ∧ s.file.handle = none

/-- All the mutable state apart from the host's continuation. -/
structure Frame where
  vm : Uxn.State
  ports : Vector Byte 0x100
  consoleVector : Word
  name : Option Word
  length : Word

def Frame.capture (s : Host.State) : Frame :=
  ⟨s.vm, s.ports, s.consoleVector, s.file.name, s.file.length⟩

def Frame.restore (f : Frame) (c : Host.Control) : Host.State :=
  { vm := f.vm, ports := f.ports, consoleVector := f.consoleVector, control := c
    file := { name := f.name, length := f.length } }

theorem Closed.restore_capture {s : Host.State} (h : Closed s) :
    (Frame.capture s).restore s.control = s := by
  simp only [Frame.capture, Frame.restore, ← h.1, ← h.2]

theorem Frame.closed (f : Frame) (c : Host.Control) : Closed (f.restore c) :=
  ⟨rfl, rfl⟩

def NoArgs : Host.Console → Prop
  | .input | .done => True
  | .argument _ _ => False

def AfterArgs : Host.Control → Prop
  | .evaluating (.arguments _) => False
  | .evaluating (.console w) | .delivering _ _ w | .console w => NoArgs w

def Residual (s : Host.State) : Prop := Closed s ∧ AfterArgs s.control

abbrev ResidualState := { s : Host.State // Residual s }

private def asFin (n : Nat) : BitVec n ≃ Fin (2 ^ n) :=
  ⟨BitVec.toFin, BitVec.ofFin, fun _ => rfl, fun _ => rfl⟩

local instance {n : Nat} : Finite (BitVec n) := Finite.of_equiv _ (asFin n).symm

namespace Frame

private abbrev Image :=
  (Word × Word × Byte × Byte × (Fin 256 → Byte) × (Byte → Byte) × (Byte → Byte) ×
    (Word → Byte)) × Option Word × Word

private def encode (f : Frame) : Image :=
  ((f.vm.pc, f.consoleVector, f.vm.mem.wstk.ptr, f.vm.mem.rstk.ptr, f.ports.get,
    f.vm.mem.wstk.data, f.vm.mem.rstk.data, f.vm.mem.ram), f.name, f.length)

private def decode : Image → Frame
  | ((pc, vector, wp, rp, ports, w, r, ram), name, length) =>
    ⟨⟨pc, ⟨ram, ⟨w, wp⟩, ⟨r, rp⟩⟩⟩, Vector.ofFn ports, vector, name, length⟩

private theorem decode_encode : Function.LeftInverse decode encode := by
  intro f
  change Frame.mk f.vm (Vector.ofFn fun i => f.ports[i.val]) _ _ _ = f
  rw [Vector.ofFn_getElem]

instance : Finite Frame := Finite.of_injective _ decode_encode.injective

/-- Compare finite memories extensionally, stopping at the first difference. -/
local instance {n : Nat} : DecidableEq (BitVec n → Byte) := fun f g =>
  decidable_of_iff (∀ i : Fin (2 ^ n), f (.ofFin i) = g (.ofFin i))
    ⟨fun h => funext fun i => h i.toFin, by rintro rfl i; rfl⟩

local instance : DecidableEq (Fin 256 → Byte) := fun f g =>
  decidable_of_iff (∀ i, f i = g i) funext_iff.symm

set_option synthInstance.maxSize 512 in
instance : DecidableEq Frame := fun x y =>
  decidable_of_iff (Frame.encode x = Frame.encode y) Frame.decode_encode.injective.eq_iff

/-- These fields select a hash bucket. Collisions still require the complete
pointwise comparison above. -/
instance : Hashable Frame where
  hash f :=
    let m := f.vm.mem
    hash (f.vm.pc, f.consoleVector, f.name, f.length, m.wstk.ptr, m.rstk.ptr,
      m.wstk.data (m.wstk.ptr - 1), m.rstk.data (m.rstk.ptr - 1))

end Frame

deriving instance DecidableEq for Host.Console, Host.ReturnTo, Host.Control

private theorem residual_injective :
    Function.Injective (fun s : ResidualState => (s.val.control, Frame.capture s.val)) := by
  intro s t h
  apply Subtype.ext
  simpa only [s.property.1.restore_capture, t.property.1.restore_capture] using
    congrArg (fun p : Host.Control × Frame => p.2.restore p.1) h

instance : DecidableEq ResidualState := fun s t =>
  decidable_of_iff ((s.val.control, Frame.capture s.val) = (t.val.control, Frame.capture t.val))
    residual_injective.eq_iff

section Transitions

variable {s t : Host.State} {b : Host.Write} {k : Option UInt8 → Host.State}
  {mem : Memory} {file : Host.File} {limit : USize}
  {read : Option (Host.File.Handle × ByteArray) → Host.State}

theorem Closed.initial (rom : ByteArray) (args : List String) :
    Closed (Host.initialState rom args) := ⟨rfl, rfl⟩

/-- An instruction never asks for stdin. Only the console does. -/
def InstructionResult (P : α → Prop) : Host.Action α → Prop
  | .step t | .output _ t => P t
  | .input _ => False
  | .readFile _ _ _ k => P (k none)

private theorem Closed.deo (h : Closed s) (m : Memory) (port value : Byte)
    (k : Patch → Host.State → α) (P : α → Prop)
    (hk : ∀ p t, Closed t → t.control = s.control → P (k p t)) :
    InstructionResult P (s.deo m port value k) := by
  unfold Host.State.deo
  dsimp only
  split <;> apply hk
  all_goals first | rfl | exact h | exact ⟨h.1, rfl⟩

theorem Closed.eval (h : Closed s) :
    InstructionResult (fun p => Closed p.2 ∧ p.2.control = s.control) (Host.step s.vm s) := by
  unfold Host.step
  split
  · exact ⟨h, rfl⟩
  · rename_i r vm k _
    cases r with
    | read8 | read16 => exact ⟨h, rfl⟩
    | write8 =>
      simp only [Host.State.respond]
      apply h.deo
      exact fun _ _ ht he => ⟨ht, he⟩
    | write16 port low high =>
      simp only [Host.State.respond]
      apply Closed.deo (s := s.write port high) h
      exact fun _ _ ht he => ⟨ht, he⟩

private theorem Residual.resume (h : Residual s) (ht : Closed t)
    {after : Host.ReturnTo} (hs : s.control = .evaluating after)
    (hc : t.control = s.control) (r : Outcome) : Residual (t.resume after r) := by
  refine ⟨by cases r <;> exact ht, ?_⟩
  have ha := h.2
  cases r with
  | next => exact hc.symm ▸ ha
  | brk =>
    rw [hs] at ha
    cases after with
    | arguments => exact ha.elim
    | console => exact ha

private def Preserves : Option (Host.Action Host.State) → Prop
  | none => True
  | some (.step t) | some (.output _ t) => Residual t
  | some (.input k) => ∀ b, Residual (k b)
  | some (.readFile _ _ _ k) => Residual (k none)

private theorem Residual.next (h : Residual s) : Preserves s.next := by
  have ha := h.2
  unfold Host.State.next
  cases hs : s.control with
  | evaluating after =>
    have hh := h.1.eval
    cases e : Host.step s.vm s <;> rw [e] at hh <;>
      first | exact hh.elim | exact h.resume hh.1 hs hh.2 _
  | delivering v k w =>
    rw [hs] at ha
    dsimp only
    split <;> exact ⟨h.1, ha⟩
  | console w =>
    rw [hs] at ha
    cases w with
    | argument => exact ha.elim
    | input =>
      dsimp only
      split
      · exact ⟨h.1, trivial⟩
      · intro v
        cases v <;> exact ⟨h.1, trivial⟩
    | done => trivial

private theorem Residual.at_action {a : Host.Action Host.State} (h : Residual s)
    (e : s.next = some a) : Preserves (some a) := e ▸ h.next

theorem Residual.step (h : Residual s) (e : s.next = some (.step t)) : Residual t :=
  h.at_action e

theorem Residual.output (h : Residual s) (e : s.next = some (.output b t)) : Residual t :=
  h.at_action e

theorem Residual.readFile (h : Residual s) (e : s.next = some (.readFile mem file limit read)) :
    Residual (read none) :=
  h.at_action e

theorem Residual.input (h : Residual s) (e : s.next = some (.input k)) (v : Option UInt8) :
    Residual (k v) :=
  (show ∀ w, Residual (k w) from h.at_action e) v

end Transitions

end Uxn.ZK.Interpreter

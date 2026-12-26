import ZKVM.Interpreter.Finite
import ZKVM.Interpreter.Stream
import ZKVM.Interpreter.Host

namespace Uxn.ZK.Interpreter
open Uxn.ZK.Interpreter.Stream Host

def returnConsole (f : Frame) : Host.ReturnTo → Console
  | .arguments args => if f.consoleVector == 0 then .done else .arguments args
  | .console work => work

structure Tick where
  frame : Frame
  brk : Bool
  writes : Writes

private def recordTick (ws : Writes) (f : Frame) : Outcome → Tick
  | .next vm => ⟨{ f with vm }, false, ws⟩
  | .brk vm => ⟨{ f with vm }, true, ws⟩

private def observe (ws : Writes) (r : Outcome × Host.State) :=
  recordTick ws (Frame.capture r.2) r.1

private def closeAction (f : Frame) : Host.Action (Outcome × Host.State) → Tick
  | .step r => observe [] r
  | .output b r => observe [b] r
  | .readFile _ _ _ k => observe [] (k none)
  | .input _ => ⟨f, false, []⟩

def Frame.tick (f : Frame) := closeAction f (fastHost f.vm (f.restore (.console .done)))

def Tick.resume (t : Tick) (after : ReturnTo) : Host.State :=
  t.frame.restore (if t.brk then .console (returnConsole t.frame after) else .evaluating after)

private theorem tick_eq (f : Frame) (a : ReturnTo) :
    f.tick = closeAction f (Host.step f.vm (f.restore (.evaluating a))) := by
  rw [Frame.tick, fastHost_eq]
  unfold Host.step
  cases Uxn.step f.vm with
  | done r => cases r <;> rfl
  | request r vm k =>
    cases r <;> simp only [Host.State.respond]
    all_goals try rfl
    all_goals
      unfold Host.State.deo
      dsimp only
      split <;> simp only [closeAction, observe] <;> try rfl

private theorem resume_eq (s : Host.State) (r : Outcome) (a : ReturnTo) (ws : Writes)
    (h : Closed s) (hc : s.control = .evaluating a) :
    (observe ws (r,s)).resume a = s.resume a r := by
  cases r <;> simp [observe, recordTick, Tick.resume, Frame.capture, Frame.restore,
    Host.State.resume, returnConsole, ← h.1, ← h.2, ← hc]
  all_goals cases a <;> rfl

theorem one (n : Nat) (f : Frame) (after : ReturnTo) (w : Stdin) (ws : Writes) (c : UInt32) :
    Finishes (n+1) (f.restore (.evaluating after)) w ⟨ws, c⟩ ↔
      ∃ r, ws = f.tick.writes ++ r ∧ Finishes n (f.tick.resume after) w ⟨r, c⟩ := by
  rw [tick_eq f after, Finishes]
  have h := (f.closed (.evaluating after)).eval
  generalize e : Host.step f.vm (f.restore (.evaluating after)) = a
  change InstructionResult _ (Host.step f.vm (f.restore (.evaluating after))) at h
  rw [e] at h
  simp only [Host.State.next, Frame.restore] at e ⊢
  rw [e]
  cases a with
  | input => exact h.elim
  | step p | output _ p =>
    obtain ⟨r,s⟩ := p
    simp only [closeAction, resume_eq s r after _ h.1 h.2, Host.Action.map]
    cases r <;> simp [observe, recordTick]
  | readFile _ _ _ k =>
    simp only [Host.Action.map, closeAction, Function.comp_apply]
    rw [resume_eq _ _ after _ h.1 h.2]
    simp only [observe]
    cases (k none).1 <;> simp [recordTick]

/-- The instruction count stops at the first BRK. No control-flow
assumptions about the ROM, the stacks, or self-modification are needed. -/
inductive Block : Frame → Nat → Frame → Writes → Prop
  | last (h : f.tick.brk = true) : Block f 1 f.tick.frame f.tick.writes
  | more (h : f.tick.brk = false) (rest : Block f.tick.frame n g ws) :
      Block f (n+1) g (f.tick.writes ++ ws)

/-- `none` means divergence. The flags distinguish a disabled console
from skipping the remainder of a single (NUL-terminated) argument. -/
abbrev Cursor := Option (Frame × Bool × Bool)

def ready (f : Frame) : Cursor := some (f, false, false)

def active (f : Frame) : Bool := (f.restore (.console .done)).read Port.System.state == 0

def residual : Cursor → Option ResidualState
  | none => none
  | some (f,done,_) =>
    some ⟨f.restore (.console (if done then .done else .input)),
      f.closed _, by cases done <;> trivial⟩

end Uxn.ZK.Interpreter

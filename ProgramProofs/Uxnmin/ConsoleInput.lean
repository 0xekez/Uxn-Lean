import ProgramProofs.Uxnmin.Chunks

set_option backward.isDefEq.respectTransparency false
namespace ProgramProofs.Uxnmin.Model
open Uxn Uxn.Host ProgramProofs.Host

/-- Input reading and final-event selection depend only on the common system port. -/
def consoleEvent (state : Byte) : IO (Byte × Byte × Bool) := do
  if state == 0 then
    if let some byte := (← (← IO.getStdin).read 1)[0]? then
      return (byte.toBitVec, 1, false)
  return (10, 4, true)

theorem next_input (state : Uxn.Host.State) (control : state.control = .console .input) :
    state.next.map Action.run = some (do
      let (value, kind, last) ← consoleEvent (state.read Port.System.state)
      pure {state with control := .delivering value kind (remaining last)}) := by
  by_cases running : state.read Port.System.state = 0#8
  · simp [Uxn.Host.State.next, control, consoleEvent, running, Action.run, bind_assoc, -bind_pure_comp]
    apply congrArg (fun f => IO.getStdin.toEIO >>= f)
    funext stream
    apply congrArg (fun f => stream.read 1 >>= f)
    funext bytes
    cases bytes[0]? <;> rfl
  · simp [Uxn.Host.State.next, control, consoleEvent, running, Action.run]
    rfl

theorem input_block {filename : String} {initialWorld : Void IO.RealWorld}
    {guest outer : Uxn.Host.State} (world : Void IO.RealWorld)
    (reachable : Reachable (.starting (Uxn.Host.file filename) initialWorld) (.running guest world))
    (image : ConsoleImage guest outer)
    (guestControl : guest.control = .console .input)
    (outerControl : outer.control = .console .input) :
    Block (Boundary filename initialWorld) (.running guest world) (.running outer world) := by
  have next (host : Uxn.Host.State) (control : host.control = .console .input) :
      Configuration.next (.running host world) = some (match consoleEvent (host.read Port.System.state) world with
        | .ok (value, kind, last) later =>
            .running {host with control := .delivering value kind (remaining last)} later
        | .error error later => .failed error later) := by
    rw [Configuration.next]
    change host.next.map ((fun action : IO Uxn.Host.State => Configuration.ofResult (action world)) ∘ Action.run) = _
    rw [← Option.map_map]
    rw [next_input host control]
    change some (Configuration.ofResult (EST.bind _ _ world)) = _
    rw [EST.bind.eq_def]
    cases consoleEvent (host.read Port.System.state) world with
    | ok event later => rcases event with ⟨value, kind, last⟩; rfl
    | error => rfl
  refine ⟨.running outer world, .refl, ?_, ?_⟩
  · simp only [label, Uxn.Host.State.next, guestControl, outerControl, image.system]
    split <;> rfl
  · rw [next guest guestControl, next outer outerControl, image.system]
    cases effect : consoleEvent (guest.read Port.System.state) world with
    | ok event later =>
      rcases event with ⟨value, kind, last⟩
      refine .some ⟨_, .refl, .delivering value kind last ?_ ?_ rfl rfl⟩
      · exact reachable.tail (by simpa only [effect] using next guest guestControl)
      · exact ⟨image.core, image.ports, image.vector, image.system, image.working, image.returning, image.outerVector⟩
    | error error later => exact .some ⟨_, .refl, .stopped rfl rfl rfl⟩

end ProgramProofs.Uxnmin.Model

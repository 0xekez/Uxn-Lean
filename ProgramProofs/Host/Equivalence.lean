import ProgramProofs.Host.IO
import ProgramProofs.Host.Reduction

/-! The StateT host transitions of 9478220, retained as a reference for the action interpreter.
The VM, host state, filename decoder, and console argument selection are unchanged. -/

open private Uxn.Host.fileName Uxn.Host.State.readFile Uxn.Host.File.read from Uxn.Host

namespace ProgramProofs.Host.Equivalence
open Uxn hiding State step
open Uxn.Host

private def readFile (mem : Memory) : StateT State IO Patch := do
  modify (·.writeWord Port.File.success 0)
  let file := (← get).file
  let some name := file.name | return {}
  try
    let handle ← match file.handle with
      | some handle => pure handle
      | none =>
        match Uxn.Host.fileName mem name with
        | none => throw (IO.userError "invalid file name")
        | some name => File.Handle.open name
    modify fun s => { s with file := { file with handle := some handle } }
    let address := (← get).readWord Port.File.read
    let bytes ← handle.read (min file.length.toNat (0x10000 - address.toNat)).toUSize
    -- Like uxn2, release the handle on a positive-length EOF read so the next read reopens it.
    if file.length != 0 && bytes.isEmpty then
      modify fun s => { s with file.handle := none }
    modify (·.writeWord Port.File.success (BitVec.ofNat 16 bytes.size))
    return { ramWrites := bytes.data.toList.zipIdx |>.map fun (byte, i) =>
      (address + BitVec.ofNat 16 i, byte.toBitVec) }
  catch _ => return {}

private def deo (mem : Memory) (port value : Byte) : StateT State IO Patch := do
  modify (·.write port value)
  match port with
  | Port.Console.vectorLow => modify fun s => { s with consoleVector := s.read Port.Console.vector ++ value }
  | Port.Console.write => (← IO.getStdout).write ⟨#[UInt8.ofBitVec value]⟩
  | Port.Console.error => (← IO.getStderr).write ⟨#[UInt8.ofBitVec value]⟩
  | Port.File.nameLow => modify fun s => { s.writeWord Port.File.success 0 with
      file := { s.file with name := some (s.readWord Port.File.name), handle := none } }
  | Port.File.lengthLow => modify fun s => { s with file.length := s.readWord Port.File.length }
  | Port.File.readLow => return ← readFile mem
  | _ => pure ()
  return {}

private def respond (mem : Memory) (request : Request) : StateT State IO (Reply request) :=
  match request with
  | .read8 port => do return { reply := (← get).read port, patch := {} }
  | .read16 port => do return { reply := (← get).readWord port, patch := {} }
  | .write8 port value => do return { reply := (), patch := ← deo mem port value }
  | .write16 port low high => do
    modify (·.write port high)
    return { reply := (), patch := ← deo mem (port + 1) low }

private def step (vm : Uxn.State) : StateT State IO Outcome :=
  match Uxn.step vm with
  | .done outcome => pure outcome
  | .request request vm resume => resume <$> respond vm.mem request

/-- One transition of the original host, including its IO. -/
def next (s : State) : Option (IO State) :=
  match s.control with
  | .evaluating after => some do
      match ← step s.vm s with
      | (.next vm, s) => return { s with vm }
      | (.brk vm, s) => return { s with vm, control := .console (match after with
          | .arguments args => if s.consoleVector == 0 then .done else .arguments args
          | .console work => work) }
  | .delivering value kind after => some do
      let s := (s.write Port.Console.read value).write Port.Console.type kind
      -- Once the console loop has started, clearing the vector skips
      -- callbacks but does not stop input consumption.
      if s.consoleVector == 0 then
        return { s with control := .console after }
      else
        return { s with vm.pc := s.consoleVector, control := .evaluating (.console after) }
  | .console (.argument bytes args) => some do
      if let byte :: bytes := bytes then
        if s.read Port.System.state == 0 && byte != 0 then
          return { s with control := .delivering byte.toBitVec 2 (.argument bytes args) }
      -- The separator is delivered even if the preceding callback set the halt flag.
      return { s with control := .delivering 10 (if args.isEmpty then 4 else 3) (.arguments args) }
  | .console .input => some do
      if s.read Port.System.state == 0 then
        -- An empty read is EOF; a NUL byte is still a console event.
        if let some byte := (← (← IO.getStdin).read 1)[0]? then
          return { s with control := .delivering byte.toBitVec 1 .input }
      -- EOF and host halt both deliver the final console event before returning.
      return { s with control := .delivering 10 4 .done }
  | .console .done => none

/-- The original host loop, using the IO transition above. -/
def run (state : State) (fuel : Option Nat := none) : IO State := do
  if fuel == some 0 then return { state with fuel }
  match next state with
  | none => return { state with fuel }
  | some action =>
      run (← action) (match state.control with
        | .evaluating _ => fuel.map Nat.pred
        | _ => fuel)
partial_fixpoint

set_option maxHeartbeats 400000 in
/-- Executing a host action gives the same IO computation as the original transition. -/
theorem next_eq (s : State) : s.next.map Action.run = next s := by
  unfold State.next next
  cases s.control with
  | evaluating after =>
    simp only [Option.map_some, Option.some.injEq, map_eq, step_eq]
    congr 1
    funext ⟨outcome, t⟩
    cases outcome <;> rfl
  | delivering value kind after =>
    dsimp only
    split <;> rfl
  | console work =>
    cases work with
    | done => rfl
    | argument bytes args =>
      cases bytes with
      | nil => rfl
      | cons b bs => dsimp only; split <;> rfl
    | input =>
      by_cases h : s.read Port.System.state = 0#8
      · simp [h, Action.run, -bind_pure_comp]
        congr 1
        funext stream
        congr 1
        funext bytes
        cases bytes[0]? <;> rfl
      · simp [h, Action.run, -bind_pure_comp]
where
  map_eq {α β : Type} (action : Action α) (f : α → β) :
      (action.map f).run = (do return f (← action.run)) := by
    cases action <;> simp [Action.map, Action.run, Function.comp_def]

  step_eq (vm : Uxn.State) (s : State) :
      (Uxn.Host.step vm s).run = step vm s := by
    unfold Uxn.Host.step step
    cases Uxn.step vm with
    | done outcome => rfl
    | request r t k => exact respond_eq s t.mem r (fun reply t => (k reply, t))

  respond_eq {α : Type} (s : State) (mem : Memory) (r : Request)
      (k : Reply r → State → α) :
      (s.respond mem r k).run = (do let (reply, t) ← respond mem r s; return k reply t) := by
    cases r <;> simp [State.respond, respond, uxn_state, Action.run.eq_1, deo_eq]

  deo_eq {α : Type} (s : State) (mem : Memory) (port value : Byte) (k : Patch → State → α) :
      (s.deo mem port value k).run = (do let (patch, t) ← deo mem port value s; return k patch t) := by
    have output (write : IO Unit) (t : State) :
        (do write; return k {} t) =
        (do let (patch, u) ← ((do write; return {}) : StateT State IO Patch) t; return k patch u) := by
      simp [uxn_state]
    unfold State.deo
    split
    · dsimp only
      erw [show (s.write Port.Console.vectorLow value).readWord Port.Console.vector =
          (s.write Port.Console.vectorLow value).read Port.Console.vector ++ value by
        simp [State.readWord, State.write, read_eq, Port.Console.vectorLow, Port.Console.vector]]
      rfl
    · exact output (Write.stdout (UInt8.ofBitVec value)).run (s.write Port.Console.write value)
    · exact output (Write.stderr (UInt8.ofBitVec value)).run (s.write Port.Console.error value)
    · rfl
    · rfl
    · exact readFile_eq _ _ _
    · unfold deo
      split <;> first | contradiction | rfl

  read_eq (s : State) (port : Byte) : s.read port = s.ports[port.toNat] := rfl

  readFile_eq {α : Type} (s : State) (mem : Memory) (k : Patch → State → α) :
      (Uxn.Host.State.readFile s mem k).run =
        (do let (patch, t) ← readFile mem s; return k patch t) := by
    have state_catch {α} (action : StateT State IO α)
        (handler : IO.Error → StateT State IO α) (state : State) :
        (tryCatch action handler) state = tryCatch (action state) (fun e => handler e state) := rfl
    have sameFile (s : State) (n : Word) : (s.writeWord Port.File.success n).file = s.file := rfl
    -- The reference clears both success bytes before attempting a read.
    -- On success the byte count overwrites that entire word.
    have write_success (a b : Byte) :
        (((s.ports.set 0xa2 0#8).set 0xa3 0#8).set 0xa2 a).set 0xa3 b =
          (s.ports.set 0xa2 a).set 0xa3 b := by
      rw [Vector.set_comm 0#8 a (by decide : 0xa3 ≠ 0xa2), Vector.set_set, Vector.set_set]
    funext w
    cases name : s.file.name with
    | none =>
      simp [Uxn.Host.State.readFile, Action.run, Uxn.Host.File.read, readFile, uxn_state, sameFile, name]
    | some address =>
      cases handle : s.file.handle
      case' none =>
        cases filename : Uxn.Host.fileName mem address
        case' some path => cases opened : File.Handle.open path w
      all_goals
        simp [*, Uxn.Host.State.readFile, Action.run, Uxn.Host.File.read, readFile,
          uxn_state, io_catch, io_bind_apply, EarlyReturnT.return, EarlyReturn.runK,
          State.readWord, State.write, State.writeWord, read_eq, Port.File.read, Port.File.success]
        try rfl
      -- Whether a handle was cached or just opened, a read error rolls
      -- back the state changes inside the reference try block.
      all_goals
        generalize File.Handle.read _ _ _ = result
        cases result with
        | error e w' => rfl
        | ok bytes w' =>
          dsimp only
          conv => lhs; whnf; dsimp only
          -- A positive-length read at EOF clears the handle.
          split <;> (conv => rhs; whnf; dsimp only) <;> erw [write_success]

/-- The two loops have identical bodies for every recursive continuation, so their
least fixed points agree for both bounded and unbounded execution. -/
theorem run_eq : @State.run = @run := by
  delta State.run run
  congr 1
  funext recur state fuel
  rw [← next_eq]
  cases state.next <;> rfl

end ProgramProofs.Host.Equivalence

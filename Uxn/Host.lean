import Uxn.Host.File
import Uxn.Host.Ports

/-! A UXN host implementing a subset of the Varvara spec [1].

The implementation is a state machine which State.next drives. This
simplifies refinement proofs about host implementations.

[1]: https://wiki.xxiivv.com/site/varvara.html  -/

namespace Uxn.Host

structure File where
  name : Option Word := none
  length : Word := 0
  handle : Option File.Handle := none

/-- The VM host runs a program in three phases. Arguments are fed in,
then standard input is. The program is notified when input is done. -/
inductive Console where
  | argument (bytes : List UInt8) (remaining : List String)
  | input
  | done

/-- Does completion of an event result in argument processing or
console work? -/
inductive ReturnTo where
  | arguments (args : List String)
  | console (work : Console)

inductive Control where
  | evaluating (after : ReturnTo)
  | delivering (value kind : Byte) (after : Console)
  | console (work : Console)

structure State where
  vm : Uxn.State
  control : Control := .evaluating (.arguments [])
  ports : Vector Byte 0x100 := .replicate _ 0
  -- uxn2 updates Console/vector only when the low-byte of its
  -- port is written to. hence, we can't derive its value from the
  -- ports' state alone.
  consoleVector : Word := 0
  -- Remaining instruction budget when State.run returns; next does not consult it.
  fuel : Option Nat := none
  -- like Console/vector, File/name and File/length cannot be derived
  -- from port state.
  file : File := {}

def State.read (s : State) (port : Byte) : Byte :=
  s.ports.get port.toFin

def State.write (s : State) (port value : Byte) : State :=
  { s with ports := s.ports.set port.toNat value port.isLt }

def State.readWord (s : State) (port : Byte) : Word :=
  s.read port ++ s.read (port + 1)

def State.writeWord (s : State) (port : Byte) (value : Word) : State :=
  (s.write port ((value >>> 8).setWidth 8)).write (port + 1) (value.setWidth 8)

def State.exitCode (s : State) : UInt32 :=
  (s.read Port.System.state &&& 0x7f).toNat.toUInt32

/-- Load a ROM and prepare its reset entry and console arguments. -/
def initialState (rom : ByteArray) (args : List String := []) : State :=
  let (memSize, romStart) := (0x10000, 0x100)
  let ram := rom.copySlice 0 ⟨Array.replicate memSize 0⟩ romStart (memSize - romStart)
  ({ vm :=
       { pc := BitVec.ofNat 16 romStart
         mem :=
           { ram := fun address => ram[address.toNat]!.toBitVec
             wstk := { data := fun _ => 0, ptr := 0 }
             rstk := { data := fun _ => 0, ptr := 0 } } }
     control := .evaluating (.arguments args) } : State).write
       Port.Console.type (if args.isEmpty then 0 else 1)

inductive Write where
  | stdout (byte : UInt8)
  | stderr (byte : UInt8)
  deriving DecidableEq, Repr

/-- A host transition needs at most one interaction with the outside world. -/
inductive Action (α : Type) where
  | step (next : α)
  | input (resume : Option UInt8 → α)
  | output (write : Write) (next : α)
  | readFile (mem : Memory) (file : File) (limit : USize)
      (resume : Option (File.Handle × ByteArray) → α)

def Action.map (f : α → β) : Action α → Action β
  | .step x => .step (f x)
  | .input k => .input (f ∘ k)
  | .output w x => .output w (f x)
  | .readFile mem file limit k => .readFile mem file limit (f ∘ k)

private def State.readFile (s : State) (mem : Memory) (k : Patch → State → α) : Action α :=
  let address := s.readWord Port.File.read
  .readFile mem s.file (min s.file.length.toNat (0x10000 - address.toNat)).toUSize fun
    | none => k {} (s.writeWord Port.File.success 0)
    | some (handle, bytes) =>
      -- A positive-length read at EOF releases the handle so the next read reopens it.
      k { ramWrites := bytes.data.toList.zipIdx.map fun (byte, i) =>
            (address + BitVec.ofNat 16 i, byte.toBitVec) }
        { s.writeWord Port.File.success (BitVec.ofNat 16 bytes.size) with
          file.handle := if s.file.length != 0 && bytes.isEmpty then none else some handle }

def State.deo (s : State) (mem : Memory) (port value : Byte)
    (k : Patch → State → α) : Action α :=
  let s := s.write port value
  match port with
  | Port.Console.vectorLow => .step (k {} { s with consoleVector := s.readWord Port.Console.vector })
  | Port.Console.write => .output (.stdout (UInt8.ofBitVec value)) (k {} s)
  | Port.Console.error => .output (.stderr (UInt8.ofBitVec value)) (k {} s)
  | Port.File.nameLow => .step (k {} { s.writeWord Port.File.success 0 with
      file := { s.file with name := some (s.readWord Port.File.name), handle := none } })
  | Port.File.lengthLow => .step (k {} { s with file.length := s.readWord Port.File.length })
  | Port.File.readLow => s.readFile mem k
  | _ => .step (k {} s)

def State.respond (s : State) (mem : Memory) (r : Request)
    (k : Reply r → State → α) : Action α :=
  match r with
  | .read8 port => .step (k ⟨s.read port, {}⟩ s)
  | .read16 port => .step (k ⟨s.readWord port, {}⟩ s)
  | .write8 port value => s.deo mem port value fun patch => k ⟨(), patch⟩
  | .write16 port low high =>
    (s.write port high).deo mem (port + 1) low fun patch => k ⟨(), patch⟩

/-- One VM instruction, before routing BRK to its host continuation. -/
def step (vm : Uxn.State) (s : State) : Action (Outcome × State) :=
  match Uxn.step vm with
  | .done result => .step (result, s)
  | .request r vm k => s.respond vm.mem r fun reply t => (k reply, t)

/-- Select the next argument, or stdin when there are no arguments left. -/
def Console.arguments : List String → Console
  | [] => .input
  | arg :: args => .argument arg.toUTF8.data.toList args

def State.resume (s : State) (after : ReturnTo) : Outcome → State
  | .next vm => { s with vm }
  | .brk vm => { s with vm, control := .console (match after with
      | .arguments args => if s.consoleVector == 0 then .done else .arguments args
      | .console work => work) }

/-- Describe one transition. Only a completed console loop returns none. -/
def State.next (s : State) : Option (Action State) :=
  match s.control with
  | .evaluating after =>
    some ((step s.vm s).map fun (result, t) => t.resume after result)
  | .delivering value kind after =>
    let s := (s.write Port.Console.read value).write Port.Console.type kind
    -- Clearing the vector skips callbacks but still consumes input.
    if s.consoleVector == 0 then
      some (.step { s with control := .console after })
    else
      some (.step { s with vm.pc := s.consoleVector, control := .evaluating (.console after) })
  | .console (.argument bytes args) =>
    -- The separator is delivered even if the preceding callback set the halt flag.
    let separator := Control.delivering 10 (if args.isEmpty then 4 else 3) (.arguments args)
    some (.step { s with control := match bytes with
      | b :: bs => if s.read Port.System.state == 0 && b != 0 then
          .delivering b.toBitVec 2 (.argument bs args)
        else separator
      | [] => separator })
  | .console .input =>
    -- Host halt also delivers the final event, without reading stdin.
    let eof := { s with control := .delivering 10 4 .done }
    if s.read Port.System.state != 0 then some (.step eof)
    else some (.input fun
      | none => eof
      | some byte => { s with control := .delivering byte.toBitVec 1 .input })
  | .console .done => none

def load (handle : IO.FS.Handle) (args : List String := [])
    (limit : Nat := 0xff00) : IO State := do
  return initialState (← handle.read limit.toUSize) args

/-- Load a ROM by filename, using the same open/read operations as `main`. -/
def file (filename : String) (args : List String := []) : IO State := do
  load (← IO.FS.Handle.mk filename .read) args

private def fileName (mem : Memory) (address : Word) : Option String := Id.run do
  let mut bytes := ByteArray.empty
  for i in [address.toNat:0x10000] do
    let byte := UInt8.ofBitVec (mem.ram (BitVec.ofNat 16 i))
    if byte == 0 then return String.fromUTF8? bytes
    bytes := bytes.push byte
  return none

private def File.read (file : File) (mem : Memory) (limit : USize) :
    IO (Option (File.Handle × ByteArray)) := do
  let some address := file.name | return none
  try
    let handle ← match file.handle with
      | some handle => pure handle
      | none =>
        let some name := fileName mem address | return none
        File.Handle.open name
    return some (handle, ← handle.read limit)
  catch _ => return none

def Write.run : Write → IO Unit
  | .stdout b => do (← IO.getStdout).write ⟨#[b]⟩
  | .stderr b => do (← IO.getStderr).write ⟨#[b]⟩

/-- Interpret a single action using the process streams and filesystem. -/
def Action.run : Action α → IO α
  | .step next => pure next
  | .input resume => do return resume (← (← IO.getStdin).read 1)[0]?
  | .output write next => do write.run; return next
  | .readFile mem file limit resume => do return resume (← file.read mem limit)

/-- Execute until completion or budget exhaustion of fuel. -/
def State.run (state : State) (fuel : Option Nat := none) : IO State := do
  if fuel == some 0 then return { state with fuel }
  match state.next with
  | none => return { state with fuel }
  | some action =>
      (← action.run).run (match state.control with
        | .evaluating _ => fuel.map Nat.pred
        | _ => fuel)
partial_fixpoint

def main (args : List String) : IO UInt32 := do
  match args with
  | [] =>
    report (← IO.getStdout) s!"usage: {← IO.appPath} file.rom [args..]\n"
  | file :: args =>
    match ← (IO.FS.Handle.mk file .read).toBaseIO with
    | .error _ =>
      report (← IO.getStderr) s!"{← IO.appPath}: {file} not found.\n"
    | .ok handle =>
      return (← (← load handle args).run).exitCode
where
  report (stream : IO.FS.Stream) (message : String) : IO UInt32 := do
    stream.putStr message
    return message.utf8ByteSize.toUInt32

end Uxn.Host

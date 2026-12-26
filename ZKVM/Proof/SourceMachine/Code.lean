import ZKVM.Proof.SourceMachine.Fields

/-! The input parsers preserve the original statement bits. A second
view gives one framed record per byte, argument boundary or write. -/
namespace Uxn.ZK.Proof.Sources
open Compiler Compute Uxn.ZK.Proof.Stream Code

def octet (b : UInt8) := wordBits b.toBitVec
def exit (c : UInt32) := wordBits c.toBitVec
def arg (s : String) := bits s.toUTF8
def argv (s : List String) := listBits arg s
def writes (w : List Host.Write) := listBits writeBits w

@[simp] theorem octet_size (b : UInt8) : (octet b).length = 8 := by simp [octet,wordBits]
@[simp] theorem exit_size (c : UInt32) : (exit c).length = 32 := by simp [exit,wordBits]

namespace Parse

theorem stdin : Parses (fun x : Stdin => bits x) (fun x => bits x) :=
  (Parses.fixed 8 octet octet_size).copyList

theorem array : Parses (fun x : ByteArray => bits x) (fun x => bits x) :=
  stdin.pull (fun x : ByteArray => x.data.toList)

theorem args : Parses argv argv :=
  (array.pull String.toUTF8).copyList

theorem invocation : Parses (fun x : Invocation => bits x) (fun x => bits x) :=
  (array.pull Invocation.rom).seq (args.pull Invocation.args)

theorem input : Parses (fun x : PublicInput => bits x) (fun x => bits x) :=
  (invocation.pull PublicInput.toInvocation).seq (Parses.nat.pull PublicInput.logSteps)

theorem log : Parses writes writes := (Parses.fixed 9 writeBits Circuits.write_size).copyList

theorem output : Parses (fun y : PublicOutput => bits y) (fun y => bits y) :=
  (log.pull PublicOutput.writes).seq ((Parses.fixed 32 exit exit_size).pull PublicOutput.exitCode)

theorem channels : Parses writes (fun xs => pack xs writeBits) :=
  (Parses.framed 9 writeBits Circuits.write_size).flat

theorem bytes : Parses (fun x : Stdin => bits x) (fun xs => pack xs octet) :=
  (Parses.framed 8 octet octet_size).flat

theorem raw : Parses (fun x : Stdin => bits x) (fun xs => xs.flatMap octet) :=
  (Parses.fixed 8 octet octet_size).flat

end Parse

def symbols (s : String) := s.toUTF8.data.toList.map some ++ [none]
def events (args : List String) := args.flatMap symbols

def token : Option UInt8 → Bits
  | none => []
  | some b => octet b

theorem Parse.symbols : Parses arg (fun x => pack (Sources.symbols x) token) := by
  have h := (Parse.bytes.pull (fun s : String => s.toUTF8.data.toList)).after (frame [])
  refine h.congr (fun _ => rfl) ?_
  intro s
  simp [Sources.symbols,pack,List.flatMap_map,token]

theorem Parse.events : Parses argv (fun args => pack (Sources.events args) token) := by
  refine Parse.symbols.flat.congr (fun _ => rfl) ?_
  intro args
  simp only [Sources.events,pack,List.flatMap_assoc]

end Uxn.ZK.Proof.Sources

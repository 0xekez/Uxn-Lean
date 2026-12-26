import ZKVM.Proof.Universal.ControllerFinite

namespace Uxn.ZK.Proof.Universal.Controller.Capture
open Uxn.ZK.Proof.Stream

def boot (x : PublicInput) := pack (Universal.initial x) (Console.initial x)
  x.args.isEmpty false false

private def fromHeader (rom : Interpreter.Stream.Rom) (args : Bool) :=
  boot ⟨⟨rom.val, if args then [""] else []⟩,0⟩

theorem fromHeader_eq (x : PublicInput) (fit : x.rom.size ≤ 0xff00) :
    fromHeader ⟨x.rom,fit⟩ (!x.args.isEmpty) = boot x := by
  have eq (rom : ByteArray) (args : List String) :
      Interpreter.Frame.capture (Host.initialState rom (if !args.isEmpty then [""] else [])) =
      Interpreter.Frame.capture (Host.initialState rom args) := by
    cases args <;> rfl
  have h (args : List String) : (if !args.isEmpty then [""] else []).isEmpty = args.isEmpty := by
    cases args <;> rfl
  simp only [fromHeader,boot,Universal.initial,Console.initial,Universal.start,eq,h]

theorem start {I : Type} {e : Source I} {n : I → Nat} {x : I → PublicInput}
    (hdr : Sources.Header e n x) (fit : ∀ i, (x i).rom.size ≤ 0xff00) :
    Stream.Produces e (fun i => control.put (boot (x i))) := by
  let rom : I → Interpreter.Stream.Rom := fun i => ⟨(x i).rom,fit i⟩
  let flag := fun i => !(x i).args.isEmpty
  have r : Stream.Produces e (fun i => Register.rom.put (rom i)) := hdr.rom
  have b : Stream.Produces e (fun i => Register.bit.put (flag i)) := hdr.hasArgs
  exact (Register.rom.combine (e := e) Register.bit (x := rom) (y := flag) r b
    (fun a t => control.put (fromHeader a t))).congr fun i =>
      congrArg _ (fromHeader_eq (x i) (fit i))

end Uxn.ZK.Proof.Universal.Controller.Capture

import ZKVM.Proof.Universal.Cpu.Interpret

namespace Uxn.ZK.Proof.Universal.Cpu
open Interpreter (Frame)
open private Interpreter.closeAction from ZKVM.Interpreter.Events

theorem deo_eq (original f : Frame) (r : Regs) (p x : Byte)
    (hv : r.vector = f.consoleVector) (hn : r.name = f.name) (hl : r.length = f.length) :
    let v : Uxn.State := {f.vm with pc := r.pc, mem.wstk.ptr := r.wsp, mem.rstk.ptr := r.rsp}
    interpret (deo r p x) f =
      Interpreter.closeAction original ((f.restore (.console .done)).deo v.mem p x fun patch t =>
        (.next (patch.apply v),t)) := by
  cases r
  simp only [deo,Host.State.deo,interpret] at *
  subst_vars
  split <;> try rfl
  split <;> first | contradiction | rfl

end Uxn.ZK.Proof.Universal.Cpu

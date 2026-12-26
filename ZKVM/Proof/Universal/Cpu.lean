import ZKVM.Proof.Universal.Cpu.Device
import ZKVM.Proof.Universal.Cpu.Bound

/-! The free byte program refines a complete instruction of the closed host.
Mode splits are on the three static flags, leaving RAM, device registers,
both stacks and program counter completely symbolic. -/
namespace Uxn.ZK.Proof.Universal
namespace Cpu
open Interpreter (Frame)

private theorem fetched (s : Uxn.State) (f : Instruction → StateM Uxn.State Uxn.Step) :
    ((fetchInstruction >>= f).run s).1 =
      ((f (Instruction.ofByte (s.mem.ram s.pc))).run {s with pc := s.pc + 1}).1 := rfl

-- As in Compact.ROM, let the kernel check conversion without expanding
-- both the host and VM recursors also in the elaborator.
open Lean Elab Tactic in
local elab "by_conversion" : tactic => do
  let g ← getMainGoal
  let some (_, x, _) := (← Meta.whnf (← g.getType)).eq? | throwError "expected equality"
  g.assign (← Meta.mkEqRefl x)
  replaceMainGoal []

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
theorem instruction (f : Frame) : interpret (cpu (regs f)) f = f.tick := by
  change interpret (execute {regs f with pc := f.vm.pc+1}
    (Instruction.ofByte (f.vm.mem.ram f.vm.pc))) f = _
  rw [Interpreter.Frame.tick,Interpreter.fastHost_eq,Host.step,Uxn.step,Uxn.stepM,fetched]
  generalize Instruction.ofByte _ = ins
  cases ins with
  | brk | jmi | jsi => by_conversion
  | lit short ret => cases short <;> cases ret <;> by_conversion
  | jci =>
    simp only [execute,pop8,setPtr,stack,interpret,regs,store,
      stackOps, StackOps.ofBytes, withStack, Uxn.Stack.dec, StateT.run, bind,
      StateT.bind, pure, get, getThe, modifyGet, MonadStateOf.modifyGet, MonadStateOf.get,
      StateT.modifyGet, Bool.false_eq_true, if_false]
    split_ifs with h <;> (first | erw [if_pos h] | erw [if_neg h]) <;> rfl
  | normal op m =>
    cases op with
    | jcn =>
      rcases m with ⟨_|_,_|_,_|_⟩ <;>
        simp only [execute,normal,beginStack,pop,pop16,pop8,pointer,setPtr,stack,interpret,regs,
        store, withMode, stackOps, StackOps.ofBytes, withStack, Uxn.Stack.dec,
        StateT.run', StateT.run, StateT.bind, bind, StateT.pure, pure, liftM,
        monadLift, MonadLift.monadLift, StateT.lift, get, getThe, modifyGet,
        MonadStateOf.modifyGet, MonadStateOf.get, StateT.get, StateT.modifyGet, Functor.map,
        StateT.map, Bool.false_eq_true, if_false, if_true] <;>
        split_ifs with h <;> (first | erw [if_pos h] | erw [if_neg h]) <;> rfl
    | deo =>
      rcases m with ⟨_|_,_|_,_|_⟩ <;>
        simp only [execute,normal,beginStack,pop,pop16,pop8,pointer,setPtr,stack,interpret,regs,
          store, Bool.false_eq_true, if_false, if_true] <;>
        rw [deo_eq f] <;> rfl
    | _ => rcases m with ⟨_|_,_|_,_|_⟩ <;> by_conversion

end Cpu

theorem cpu_correct : CpuLaw cpu := by
  intro f
  rw [Cpu.run,Cpu.instruction]

end Uxn.ZK.Proof.Universal

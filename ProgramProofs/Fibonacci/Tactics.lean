import ProgramProofs.Host.Host

namespace ProgramProofs.Fibonacci
open Uxn Uxn.Host ProgramProofs.Host

private theorem deo_consoleVectorLow (s : Uxn.Host.State) (mem : Memory) (value : Byte)
    (k : Patch → Uxn.Host.State → α) :
    s.deo mem 0x11#8 value k = .step (k {} { s.write 0x11 value with
      consoleVector := (s.write 0x11 value).readWord Port.Console.vector }) := rfl

private theorem deo_systemState (s : Uxn.Host.State) (mem : Memory) (value : Byte)
    (k : Patch → Uxn.Host.State → α) :
    s.deo mem 0x0f#8 value k = .step (k {} (s.write 0x0f value)) := rfl

/-- Unfold one host iteration and symbolically execute its VM instruction. -/
scoped macro "host_step" "[" facts:term,* "]" : tactic => `(tactic| (
  all_goals try simp only [evaluate, Uxn.Host.State.write]
  rw [run_next]
  all_goals try simp only [Uxn.Host.State.next]
  all_goals try simp [uxn_state, Uxn.Host.step]
  all_goals try conv =>
    pattern Uxn.step _
    simp (disch := decide) only [machine, Uxn.step, stepM, fetchInstruction, fetchByte,
      StateT.run, Bind.bind, StateT.bind, modifyGet, MonadStateOf.modifyGet,
      StateT.modifyGet, Pure.pure, StateT.pure, $[$facts:term],*]
    simp (disch := decide) [$[$facts:term],*, getElem!_pos, ByteArray.getElem_eq_getElem_data]
    dsimp [Uxn.Instruction.ofByte]
    simp [uxn_state, uxn_step]
    simp (disch := decide) [$[$facts:term],*, getElem!_pos, ByteArray.getElem_eq_getElem_data]
  all_goals try dsimp [Request.Result]
  all_goals try simp [Uxn.Host.State.respond, uxn_state]
  all_goals try simp [deo_consoleVectorLow, deo_systemState, Host.State.readWord, Host.State.read, Host.State.write,
    Patch.apply, uxn_state, Function.update_apply,
    BitVec.sub_eq_add_neg, BitVec.add_assoc, Vector.get, Fin.cast, Array.getElem_set]))

end ProgramProofs.Fibonacci

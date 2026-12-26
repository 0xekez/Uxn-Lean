import ZKVM.Proof.Universal.Cpu.Program

namespace Uxn.ZK.Proof.Universal
open Cpu

set_option maxHeartbeats 4000000 in
/-- The longest instruction is ROT2, which fetches a byte then reads and
writes three words. This includes device bookkeeping on host outputs. -/
theorem cpu_access : AccessBound cpu 13 := by
  intro r st
  change ((execute {r with pc := r.pc+1}
    (Instruction.ofByte (st (.ram r.pc)))).record st).length + 1 ≤ 13
  generalize Instruction.ofByte _ = ins
  cases ins with
  | brk | jmi | jsi => exact of_decide_eq_true rfl
  | lit s ret => cases s <;> exact of_decide_eq_true rfl
  | jci =>
    simp only [execute,pop8,Bus.record]
    split <;> exact of_decide_eq_true rfl
  | normal op m =>
    rcases m with ⟨short,keep,ret⟩
    cases op with
    | jcn =>
      cases short <;>
        simp only [execute,normal,pop,pop16,pop8,Bus.record,Bool.false_eq_true,if_true,if_false] <;>
        split <;> exact of_decide_eq_true rfl
    | deo =>
      cases short <;>
        simp only [execute,normal,pop,pop16,pop8,deo,Bus.record,Bool.false_eq_true,if_true,if_false] <;>
        split <;> exact of_decide_eq_true rfl
    | _ => cases short <;> exact of_decide_eq_true rfl

end Uxn.ZK.Proof.Universal

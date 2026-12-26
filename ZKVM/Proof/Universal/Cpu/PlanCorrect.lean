import ZKVM.Proof.Universal.Cpu.Dispatch

/-! The static plan describes the very same traffic as the checked bus
program for arbitrary, possibly inconsistent, old bytes. -/
namespace Uxn.ZK.Proof.Universal.Cpu

private theorem render_arithmetic (r : Regs) (b : Window) (m : Mode) (k : Alu.Kind) :
    (Input.mk r b m.ret m.keep).render (Plan.arithmetic k m.short) =
      follow b (normal {r with pc := r.pc+1} k.op m) 1 := by
  rw [← Alu.operation_eq k]
  rcases m with ⟨_|_,_|_,_|_⟩ <;> cases k <;> rfl

private theorem jump_byte (r : Regs) (x : Byte) :
    jump r false (x.setWidth 16) = {r with pc := r.pc + x.signExtend 16} := by
  simp [jump,BitVec.setWidth_setWidth_of_le]

set_option maxHeartbeats 4000000 in
theorem render_correct (r : Regs) (b : Window) (ins : Instruction) :
    (Input.mk r b (flags ins).1 (flags ins).2).render (Plan.build (shape b ins)) =
      follow b (execute {r with pc := r.pc+1} ins) 1 := by
  cases ins with
  | brk | jmi | jsi => rfl
  | lit s ret => cases s <;> cases ret <;> rfl
  | jci =>
    simp only [flags,shape,execute,pop8,follow]
    cases b 1 != 0 <;> rfl
  | normal op m =>
    cases op with
    | deo => exact render_deo r b m
    | jcn =>
      rcases m with ⟨_|_,_|_,_|_⟩ <;>
        simp only [flags,shape,execute,normal,pop,pop16,pop8,follow,Bool.false_eq_true,if_true,
          if_false,Nat.reduceAdd,jump_byte] <;> split_ifs <;> rfl
    | jmp | jsr =>
      rcases m with ⟨_|_,_|_,_|_⟩ <;>
        simp only [flags,shape,execute,normal,pop,pop16,pop8,follow,push,push8,Bool.false_eq_true,
          if_true,if_false,Nat.reduceAdd,jump_byte] <;> rfl
    | inc => exact render_arithmetic r b m .inc
    | equ => exact render_arithmetic r b m .equ
    | neq => exact render_arithmetic r b m .neq
    | gth => exact render_arithmetic r b m .gth
    | lth => exact render_arithmetic r b m .lth
    | add => exact render_arithmetic r b m .add
    | sub => exact render_arithmetic r b m .sub
    | mul => exact render_arithmetic r b m .mul
    | div => exact render_arithmetic r b m .div
    | and => exact render_arithmetic r b m .and
    | ora => exact render_arithmetic r b m .ora
    | eor => exact render_arithmetic r b m .eor
    | sft => exact render_arithmetic r b m .sft
    | _ => rcases m with ⟨_|_,_|_,_|_⟩ <;> rfl

def chosen (b : Window) := Plan.build (shape b (Instruction.ofByte (b 0)))

theorem transaction_correct (r : Regs) (b : Window) :
    (inputs r b).transaction (chosen b) = follow b (cpu r) 0 := by
  unfold inputs Input.transaction cpu chosen
  rw [follow,← render_correct,fetched_flags]

theorem transaction_iff (r : Regs) (xs : List Access) (t : Retire) :
    Bus.Matches (cpu r) xs t ↔
    (inputs r (window xs)).transaction (chosen (window xs)) = (xs,t) := by
  rw [matches_iff,transaction_correct]

end Uxn.ZK.Proof.Universal.Cpu

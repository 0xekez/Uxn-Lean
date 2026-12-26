import ZKVM.Proof.Universal.Typed

namespace Uxn.ZK.Proof.Universal.Controller
open Cpu Cpu.Air Cpu.PageUnit Cpu.SlotRouter AdjacentAir

variable {K : Type} [Field K] {d : Nat}
variable (K : Type) [Field K] (d : Nat) (exit : UInt32) (a : Data) (b : Console.Cell)
  (arm : Arm)

set_option maxHeartbeats 4000000

theorem uint8_zero (x : UInt8) : x.toBitVec = 0#8 ↔ x = 0 := byte_zero x

theorem disabled (s : Status) :
    Vanish ((typed K d false s a b).requirements exit arm) ↔ arm = .hold := by
  cases arm <;> simp only [typed,Context.requirements.eq_def,check_cons,check_nil,liftBit] <;> simp

/-- Each active host phase admits precisely its legal controller arms.
After decoding the row, only the idle mode and the argument flags remain. -/
theorem legal_iff (s : Status) :
    Vanish ((typed K d true s a b).requirements exit arm) ↔ Legal exit a b s arm := by
  rcases s with _|⟨⟨r,_|k|⟨v,t,k⟩|⟨⟨i,j⟩|_|_⟩⟩,e⟩
  all_goals cases arm <;> simp +contextual [typed,Context.requirements.eq_def,Context.polling,Context.delivering,Context.processor,
      check_cons,check_nil,vanish_append,equal_iff,Link.encode,Link.ended,Phase.encode,
      Phase.start,Phase.running,Phase.emit,Phase.polling,Phase.idle,Work.encode,Work.input,Work.finish,
      Work.argument,Row.encode,brk_encode,Data.signals,Signals.encode,Signals.payload,vector,status,
      high,low,sub_eq_zero,bits_injective.eq_iff,Registers.encode_injective.eq_iff,uint8_zero,
      lift_injective.eq_iff,exit_iff,Legal,Follows,Route,and_assoc]
  case none.padding => cases a.mode <;> simp
  case some.poll.arg.separator flag _ => cases flag <;> simp [sub_eq_zero, high, low]
  all_goals grind

end Uxn.ZK.Proof.Universal.Controller

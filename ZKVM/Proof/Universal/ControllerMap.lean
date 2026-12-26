import ZKVM.Proof.Universal.Typed

/-! Interpretation commutes with the controller's affine tests.
This includes the register and continuation layouts and both write
lanes. The public branch constants are unchanged by interpretation. -/
namespace Uxn.ZK.Proof.Universal.Controller
open Cpu Cpu.Air AdjacentAir
variable {K : Type} [Field K] {k d n : Nat}

theorem map_registers {R S : Type} (g : R → S) (s : Registers R) :
    Registers.layout.symm (s.map g) = g ∘ Registers.layout.symm s := by
  have read (p : Lane R 81) : (Registers.layout p).map g = Registers.layout (g ∘ p) := rfl
  apply Registers.layout.injective
  rw [Equiv.apply_symm_apply,← read,Equiv.apply_symm_apply]

variable (r : Lane K k)

theorem Form.map_equal (a b : Lane (Form K k) n) :
    (equal a b).map (atRow r) = equal (atRow r ∘ a) (atRow r ∘ b) := by
  simp only [equal,List.map_ofFn,Function.comp_def,at_sub]

theorem Form.map_bit (a : Bool) :
    atRow r (liftBit a) = liftBit a := by
  cases a <;> rfl

theorem Form.map_bits (a : BitVec n) :
    atRow r ∘ bits (Form K k) a = bits K a := funext fun _ => map_bit r _

theorem Form.map_write (x : Retirement (Form K k)) :
    atRow r ∘ Writes.fromCpu x = Writes.fromCpu (x.map (atRow r)) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => rfl

theorem Result.map_check (u v : Result (Form K k) d) :
    (u.check v).map (Form.atRow r) = (u.map (Form.atRow r)).check (v.map (Form.atRow r)) := by
  simp only [check,map,List.map_append,Form.map_equal,Link.layout_map,List.map_cons,
    List.map_nil,Form.at_sub]

namespace Context
open Form
variable (u : Context (Form K k) d)

theorem map_requirements (exit : UInt32) (a : Arm) :
    (u.requirements exit a).map (atRow r) = (u.map (atRow r)).requirements exit a := by
  cases a <;>
    simp only [requirements.eq_def,processor,delivering,polling,List.map_cons,List.map_nil,
      List.map_append,map_equal,at_add,at_sub,at_one,map_bit,
      Context.map,Link.map,Phase.map,Work.map,Delta.map,SlotRouter.Signals.map,Row.map,
      Retirement.map,map_registers,Function.comp_apply] <;> try rfl
  · rename_i status last
    cases status <;> rfl
  · split
    · rw [map_equal,map_bits]
      rfl
    · rfl

theorem map_destination (empty : Bool) (a : Arm) :
    (u.destination empty a).map (atRow r) = (u.map (atRow r)).destination empty a := by
  cases a <;> simp only [destination,retired,silent,send,ending,Result.map,Link.map,
    Phase.map,Work.map,Context.map,Delta.map,Row.map,map_write,Phase.emit,map_bits] <;> try rfl
  all_goals
    first
    | cases empty <;> rfl
    | rename_i status last; cases last <;> rfl

theorem map_tests (empty : Bool) (exit : UInt32) (out : Result (Form K k) d) (a : Arm) :
    (u.tests empty exit out a).map (atRow r) =
      (u.map (atRow r)).tests empty exit (out.map (atRow r)) a := by
  rw [tests,List.map_append,map_requirements,Result.map_check,map_destination]
  rfl

end Context

end Uxn.ZK.Proof.Universal.Controller

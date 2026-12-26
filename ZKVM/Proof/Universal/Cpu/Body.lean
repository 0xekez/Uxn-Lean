import ZKVM.Proof.Universal.Cpu.Blend

/-! The complete logical CPU row starts with 615 externally connected
columns and then the selector, stack, address and ALU witnesses.
The physical layout distributes multiplication over sixteen rows. -/
namespace Uxn.ZK.Proof.Universal.Cpu
open Air Proximity Lanes
variable {R S : Type}

structure Aux (R : Type) where
  select : Select.Columns R
  stack : Stack.Columns R
  address : Address.Columns R
  a : Lane R 16
  b : Lane R 16
  alu : Alu.Columns R

structure Body (R : Type) where
  row : Row R
  aux : Aux R

def Aux.map (g : R → S) (w : Aux R) : Aux S :=
  ⟨w.select.map g,w.stack.map g,w.address.map g,g ∘ w.a,g ∘ w.b,w.alu.map g⟩

def Body.map (g : R → S) (p : Body R) : Body S := ⟨p.row.map g,p.aux.map g⟩

def Row.old [Zero R] (r : Row R) : Tests.Bytes R := fun i =>
  if h : i < 13 then (r.slots ⟨i,h⟩).old else fun _ => 0

theorem old_encode [Zero R] [One R] (r : Regs) (xs : List Access) (t : Retire)
    (h : xs.length ≤ 13) :
    (Row.encode R r xs t).old = Tests.lift R (window xs) := by
  funext i
  simp only [Row.old,Row.encode,Tests.lift,window]
  split
  · cases xs[i]? <;> simp [Slot.encode,bits_zero]
  · rename_i hi
    rw [List.getElem?_eq_none (by omega)]
    simp [bits_zero]

def Aux.honest (f : Binary) (r : Regs) (b : Window) : Aux f.K :=
  let v := inputs r b
  let s := shape b (Instruction.ofByte (b 0))
  let a := v.word 0 0 (Plan.build s).a
  let c := v.word 0 0 (Plan.build s).b
  ⟨Select.honest f b,Stack.honest f v,Address.honest f v,bits f.K a,bits f.K c,
    Alu.honest f s.division a c⟩

def Aux.operand [Zero R] (b : Tests.Bytes R) : Plan.W → Lane R 16
  | .little i j => cat (b i) (b j)
  | .byte i => extended (b i)
  | _ => fun _ => 0

theorem Aux.operand_exact [Zero R] [One R] (v : Input) (x : Plan.W)
    (h : x.operandOnly = true) :
    operand (Tests.lift R v.old) x = bits R (v.word 0 0 x) := by
  cases x <;> try contradiction
  · exact extended_bits _
  · simp only [operand,Tests.lift,cat_bits,Input.word,little]
  · exact bits_zero.symm

def Aux.residuals [CommRing R] (r : Registers R) (b : Tests.Bytes R) (w : Aux R) : List R :=
  let weights := w.select.enabled
  Select.residuals b w.select ++
  Stack.residuals r (b 0 6) (b 0 7) w.stack ++
  Address.residuals r.pc b w.address ++
  equal w.a (mix weights fun s => operand b (Plan.build s).a) ++
  equal w.b (mix weights fun s => operand b (Plan.build s).b) ++
  Alu.residuals (Select.division w.select) w.a w.b w.alu

theorem Aux.correct (f : Binary) (r : Regs) (b : Window) (w : Aux f.K) :
    Vanish (residuals (Registers.encode f.K r) (Tests.lift f.K b) w) ↔ w = honest f r b := by
  let v := inputs r b
  let s := shape b (Instruction.ofByte (b 0))
  have a := operand_exact (R := f.K) v (Plan.build s).a (Plan.legal s).1
  have c := operand_exact (R := f.K) v (Plan.build s).b (Plan.legal s).2.1
  have stack (t : Stack.Columns f.K) :
      Vanish (Stack.residuals (Registers.encode f.K r) (Tests.lift f.K b 0 6)
        (Tests.lift f.K b 0 7) t) ↔ t = Stack.honest f v := Stack.correct f v t
  have addr (t : Address.Columns f.K) :
      Vanish (Address.residuals (Registers.encode f.K r).pc (Tests.lift f.K b) t) ↔
      t = Address.honest f v := Address.correct f v t
  have ma : mix (Select.honest f b).enabled (fun x => operand (Tests.lift f.K b) (Plan.build x).a) =
      bits f.K (v.word 0 0 (Plan.build s).a) := (mix_single s _).trans a
  have mc : mix (Select.honest f b).enabled (fun x => operand (Tests.lift f.K b) (Plan.build x).b) =
      bits f.K (v.word 0 0 (Plan.build s).b) := (mix_single s _).trans c
  obtain ⟨u,t,z,x,y,l⟩ := w
  simp only [residuals,vanish_append,Select.correct f,stack,addr,equal_iff,and_assoc]
  constructor
  · rintro ⟨rfl,rfl,rfl,rfl,rfl,h⟩
    rw [ma,mc,Select.division_honest,Alu.correct] at h
    rw [ma,mc,h]
    rfl
  · intro h
    cases h
    rw [ma,mc,Select.division_honest,Alu.correct]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Uxn.ZK.Proof.Universal.Cpu

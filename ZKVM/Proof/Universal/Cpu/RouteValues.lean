import ZKVM.Proof.Universal.Cpu.PortBase

/-! Convert a static layout to linear forms over committed columns.
Each source is a register wire, a byte from a fixed packet position,
or the output of one of the checked arithmetic gadgets. -/
namespace Uxn.ZK.Proof.Universal.Cpu
open Air Lanes Proximity Plan

structure Wires (R : Type) where
  r : Registers R
  b : Tests.Bytes R
  aux : Aux R
  product : Lane R 32

namespace Wires
variable {R S : Type}

def map (g : R → S) (q : Wires R) : Wires S :=
  ⟨q.r.map g,fun i => g ∘ q.b i,q.aux.map g,g ∘ q.product⟩

def honest (f : Binary) (r : Regs) (b : Window) : Wires f.K :=
  let w := Aux.honest f r b
  ⟨Registers.encode f.K r,Tests.lift f.K b,w.cleared,w.product⟩

def ret (q : Wires R) := q.b 0 6

def word [CommRing R] (q : Wires R) : W → Lane R 16
  | .pc => q.r.pc
  | .pc1 => Address.value q.r.pc q.b q.aux.address 0
  | .pc2 => Address.value q.r.pc q.b q.aux.address 1
  | .pc3 | .skip => Address.value q.r.pc q.b q.aux.address 2
  | .rel => Address.value q.r.pc q.b q.aux.address 3
  | .relNext => Address.value q.r.pc q.b q.aux.address 4
  | .zeroNext => extended (Address.next q.b q.aux.address)
  | .absNext => Address.value q.r.pc q.b q.aux.address 5
  | .imm1 => Address.value q.r.pc q.b q.aux.address 6
  | .imm2 => Address.value q.r.pc q.b q.aux.address 7
  | .vector => q.r.vector
  | .name => q.r.name
  | .length => q.r.length
  | .byte i => extended (q.b i)
  | .pair i j | .little i j => cat (q.b i) (q.b j)
  | .alu k => Alu.portResult q.aux.a q.aux.b q.aux.alu q.product k
  | .zero => fun _ => 0

def byte [CommRing R] (q : Wires R) : B → Lane R 8
  | .old i => q.b i
  | .high x => high (q.word x)
  | .low x => low (q.word x)
  | .constant x => bits R x
  | .nextPort => Address.next q.b q.aux.address

def address [CommRing R] (q : Wires R) (p : Plan) : Plan.Address → Lane R 17
  | .ram x => ram (q.word x)
  | .port x => port (q.byte x)
  | .pop i => bank q.ret (Stack.pop q.aux.stack i)
  | .push i => bank q.ret (Stack.push q.aux.stack p.pops i)
  | .other i => bank (1-q.ret) (Stack.opposite q.r q.aux.stack i)

def tag (b : Window) := shape b (Instruction.ofByte (b 0))

variable (f : Binary) (r : Regs) (b : Window)

theorem word_honest (x : W) (h : x.legal (tag b).division = true) :
    (honest f r b).word x = bits f.K ((inputs r b).value (chosen b) x) := by
  let v := inputs r b
  have val (i : Fin 8) : Address.value (honest f r b).r.pc (honest f r b).b
      (honest f r b).aux.address i = bits f.K ((Address.terms v i).1 + (Address.terms v i).2) :=
    Address.value_honest f v i
  cases x with
  | pc | vector | name | length | zero => first | rfl | exact bits_zero.symm
  | pair => exact cat_bits _ _
  | little => rw [Input.value,Input.word,Lanes.little]; exact cat_bits _ _
  | byte => exact extended_bits _
  | zeroNext =>
    rw [word,show Address.next (honest f r b).b (honest f r b).aux.address = _ from
      Address.next_honest f v]
    exact extended_bits _
  | alu k =>
    have e : (tag b).division = k.divide := (beq_iff_eq.mp h).symm
    let u := Aux.honest f r b
    change Alu.portResult u.a u.b u.cleared.alu u.product k = _
    rw [Alu.portResult_product]
    change Alu.result _ _ (Alu.honest f (tag b).division _ _) k = _
    rw [e]
    exact Alu.result_honest f k _ _
  | imm1 | imm2 =>
    have three (x : Word) : x+1+1+1 = x+3 := by simp only [BitVec.add_assoc]; rfl
    rw [word,val,Input.value,Input.word,three]
    rfl
  | _ =>
    rw [word,val]
    simp only [Address.terms,Input.value,Input.word,Lanes.little,BitVec.add_assoc]
    rfl

theorem byte_honest (x : B) (h : x.legal (tag b).division = true) :
    (honest f r b).byte x = bits f.K ((inputs r b).byte (chosen b) x) := by
  cases x with
  | old | constant => rfl
  | high v => rw [byte,word_honest f r b v h,high_bits]; rfl
  | low v => rw [byte,word_honest f r b v h,low_bits]; rfl
  | nextPort => exact Address.next_honest f (inputs r b)

theorem addr_honest (x : Plan.Address) (h : x.legal (tag b).division = true) :
    (honest f r b).address (chosen b) x = bits f.K
      (BitVec.ofNat 17 ((inputs r b).addr (chosen b) x).code) := by
  let v := inputs r b
  have eq : (honest f r b).aux.stack = Stack.honest f v := rfl
  have rt : (honest f r b).ret = liftBit v.ret := rfl
  cases x with
  | ram w => rw [address,word_honest _ _ _ w h,ram_bits]; rfl
  | port w => rw [address,byte_honest _ _ _ w h,port_bits]; rfl
  | pop i => rw [address,eq,Stack.pop_honest,rt,bank_bits]; rfl
  | push i => rw [address,eq,Stack.push_honest,rt,bank_bits]; rfl
  | other i =>
    rw [address,eq,rt,← lift_not f]
    change bank _ (Stack.opposite (Registers.encode f.K v.r) _ _) = _
    rw [Stack.opposite_honest,bank_bits]
    rfl

end Wires
end Uxn.ZK.Proof.Universal.Cpu

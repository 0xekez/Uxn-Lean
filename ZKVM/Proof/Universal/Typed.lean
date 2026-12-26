import ZKVM.Proof.Universal.Arms
import ZKVM.Proof.Universal.Cpu.Exact

namespace Uxn.ZK.Proof.Universal.Controller
open Cpu Cpu.Air Cpu.PageUnit Cpu.SlotRouter AdjacentAir

def cursors : Console.Resume → Nat × Nat
  | .arg i j => (i,j)
  | _ => (0,0)

def pointer : Status → Nat × Nat
  | some (⟨_,.poll k⟩,_) | some (⟨_,.eval k⟩,_) | some (⟨_,.deliver _ _ k⟩,_) => cursors k
  | _ => (0,0)

def vector : Status → Word
  | none => 0
  | some (s,_) => s.regs.vector

def status (a : Data) : Byte := if a.mode = .poll then a.status else 0

variable {K : Type} [Field K] {d : Nat}

def typed (K : Type) [Field K] (d : Nat) (en : Bool) (s : Status) (a : Data)
    (b : Console.Cell) : Context K d :=
  ⟨liftBit en,Link.encode K d s,Row.encode K a.regs a.accesses a.retire,
    a.signals K,bits K b.value.toBitVec,liftBit b.final,
    ⟨bits K (BitVec.ofNat d (pointer s).1+1),bits K (BitVec.ofNat d (pointer s).2+1),
     liftBit (decide (vector s = 0)),liftBit (decide (a.retire.state.vector = 0)),
     liftBit (decide (status a = 0)),liftBit (decide (b.value.toBitVec = 0))⟩⟩

theorem state_encode (t : Retire) : (Retirement.encode K t).state = Registers.encode K t.state := by
  unfold Retirement.encode
  split <;> rfl

theorem brk_encode (t : Retire) : (Retirement.encode K t).brk = liftBit t.brk := by
  unfold Retirement.encode
  split <;> rfl

theorem check_cons (x : K) (xs : List K) :
    Vanish (x :: xs) ↔ x = 0 ∧ Vanish xs := List.forall_mem_cons

theorem check_nil : Vanish ([] : List K) := by simp [Vanish]

theorem high (x : Bool) : (liftBit x : K) = 1 ↔ x = true := by
  cases x <;> simp [liftBit]

theorem low (x : Bool) : (liftBit x : K) = 0 ↔ x = false := by
  cases x <;> simp [liftBit]

theorem byte_zero (x : UInt8) : x.toBitVec = 0 ↔ x = 0 := by
  change x.toBitVec = (0 : UInt8).toBitVec ↔ _
  exact UInt8.toBitVec_inj

def code (b : Byte) := ((b &&& 0x7f).toNat.toUInt32)

theorem low_seven (v : Byte) :
    (fun i : Fin 7 => bits K v i.castSucc) = bits K (v.setWidth 7) := by
  funext i
  simp [bits,i.isLt]

theorem code_nat (v : Byte) : (code v).toNat = (v.setWidth 7).toNat := by
  have e : v &&& 0x7f = (v.setWidth 7).setWidth 8 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    change (v &&& (BitVec.allOnes 7).setWidth 8).getLsbD i = _
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes,
      hi, decide_true, Bool.true_and, Bool.and_comm]
  change (UInt32.ofNat (v &&& 0x7f).toNat).toNat = _
  rw [e,UInt32.toNat_ofNat',BitVec.toNat_setWidth]
  have := (v.setWidth 7).isLt
  omega

theorem exit_iff (exit : UInt32) (v : Byte) :
    Vanish (if exit.toNat < 128 then equal (fun i : Fin 7 => bits K v i.castSucc)
       (bits K (BitVec.ofNat 7 exit.toNat)) else [1]) ↔ code v = exit := by
  have lt := (v.setWidth 7).isLt
  have e := code_nat v
  split
  · rw [equal_iff,low_seven,bits_injective.eq_iff,← BitVec.toNat_inj,BitVec.toNat_ofNat,
      ← UInt32.toNat_inj]
    omega
  · simp only [check_cons,one_ne_zero,false_and,← UInt32.toNat_inj,false_iff]
    omega

def Route (exit : UInt32) (a : Data) (b : Console.Cell) (eof : Bool) (s : Console.State) :
    Arm → Prop
  | .hold | .padding => False
  | .execute => (match s.mode with | .reset | .eval _ => True | _ => False) ∧ a.retire.brk = false
  | .resetStop => s.mode = .reset ∧ a.retire.brk = true ∧ a.retire.state.vector = 0
  | .resetStart => s.mode = .reset ∧ a.retire.brk = true ∧ a.retire.state.vector ≠ 0
  | .resume => (match s.mode with | .eval _ => True | _ => False) ∧ a.retire.brk = true
  | .bypass => (match s.mode with | .deliver .. => True | _ => False) ∧ s.regs.vector = 0
  | .invoke => (match s.mode with | .deliver .. => True | _ => False) ∧ s.regs.vector ≠ 0
  | .argument => (match s.mode with | .poll (.arg ..) => True | _ => False) ∧
      a.status = 0 ∧ b.value ≠ 0
  | .separator z last => (match s.mode with | .poll (.arg ..) => True | _ => False) ∧
      b.final = last ∧ (if z then a.status ≠ 0 else b.value = 0)
  | .interrupted => s.mode = .poll .stdin ∧ a.status ≠ 0
  | .endOfFile => s.mode = .poll .stdin ∧ a.status = 0
  | .getByte => s.mode = .poll .stdin ∧ a.status = 0 ∧ eof = false
  | .halt => s.mode = .poll .done ∧ code a.status = exit

def Legal (exit : UInt32) (a : Data) (b : Console.Cell) : Status → Arm → Prop
  | none, arm => arm = .padding ∧ a.mode = .idle
  | some (s,eof), arm => Follows a s ∧ Route exit a b eof s arm

end Uxn.ZK.Proof.Universal.Controller

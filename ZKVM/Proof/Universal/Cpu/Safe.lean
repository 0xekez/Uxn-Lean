import ZKVM.Proof.Universal.Cpu.SelectDegree
import ZKVM.Proof.Universal.Cpu.AluLayout
import ZKVM.Proof.Universal.Cpu.AddressDegree

namespace Uxn.ZK.Proof.Universal.Cpu

def Shape.division : Shape → Bool
  | .ordinary .div _ => true
  | _ => false

namespace Plan
def W.operandOnly : W → Bool
  | .byte _ | .little _ _ | .zero => true
  | _ => false

def W.legal (div : Bool) : W → Bool
  | .alu k => k.divide == div
  | _ => true

def B.legal (div : Bool) : B → Bool
  | .high x | .low x => x.legal div
  | _ => true

def Address.legal (div : Bool) : Address → Bool
  | .ram x => x.legal div
  | .port x => x.legal div
  | _ => true

def Call.legal (div : Bool) : Call → Bool
  | .read x => x.legal div
  | .write x y => x.legal div && y.legal div

def Print.legal (div : Bool) : Print → Bool
  | .stdout x | .stderr x => x.legal div
  | .none => true

def Legal (p : Plan) (div : Bool) :=
  p.a.operandOnly = true ∧ p.b.operandOnly = true ∧
  p.calls.all (Call.legal div) = true ∧ p.pc.legal div = true ∧ p.vector.legal div = true ∧
  p.name.legal div = true ∧ p.length.legal div = true ∧ p.out.legal div = true

instance (p : Plan) (div : Bool) : Decidable (p.Legal div) := by unfold Legal; infer_instance

set_option maxHeartbeats 1200000 in
theorem legal (s : Shape) : (build s).Legal s.division := by
  cases s with
  | ordinary op mode => cases mode <;> cases op <;> decide
  | deo mode d => cases mode <;> cases d <;> decide
  | literal b | jcnTaken b | jci b => cases b <;> decide
  | _ => decide

end Plan

open Air
variable {R : Type}

def Select.division [CommRing R] (w : Columns R) :=
  w.enabled (.ordinary .div false) + w.enabled (.ordinary .div true)

theorem Select.division_honest (f : Proximity.Binary) (b : Window) :
    division (honest f b) = liftBit (shape b (Instruction.ofByte (b 0))).division := by
  simp only [division,honest,Shape.single]
  generalize shape b _ = s
  cases s with
  | ordinary op mode => cases op <;> cases mode <;> simp [Shape.division,liftBit]
  | _ => simp [Shape.division,liftBit]

end Uxn.ZK.Proof.Universal.Cpu

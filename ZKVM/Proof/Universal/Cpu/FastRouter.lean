import ZKVM.Proof.Universal.Cpu.RetireFast

/-! The compiled physical evaluator uses grouped column sources.
A compiler rewrite preserves the original formula over every ring.
Its correctness and degree proofs therefore apply unchanged. -/
namespace Uxn.ZK.Proof.Universal.Cpu
open Air Groups
variable {R : Type} [CommRing R]

namespace Aux

private def key (x : Plan.W) : Option Plan.W :=
  match x with
  | .little _ _ | .byte _ => some x
  | _ => none

def operandA := compile fun s => key (Plan.build s).a
def operandB := compile fun s => key (Plan.build s).b

private theorem operand_value (b : Tests.Bytes R) (x : Plan.W) :
    operand b x = ((key x).map (operand b)).getD (fun _ => 0) := by
  cases x <;> rfl

def portFast (r : Registers R) (b : Tests.Bytes R) (w : Aux R) (z : Lane R 32) : List R :=
  let weights := w.select.enabled
  Select.residuals b w.select ++
  Stack.residuals r (b 0 6) (b 0 7) w.stack ++
  Address.residuals r.pc b w.address ++
  equal w.a (Groups.prepare weights operandA (operand b)).get ++
  equal w.b (Groups.prepare weights operandB (operand b)).get ++
  Alu.port (Select.division w.select) w.a w.b w.alu z

theorem portFast_eq (r : Registers R) (b : Tests.Bytes R) (w : Aux R) (z : Lane R 32) :
    portFast r b w z = port r b w z := by
  have eq (tag : Shape → Plan.W) :
      lane w.select.enabled (compile fun s => key (tag s)) (operand b) =
      mix w.select.enabled (fun s => operand b (tag s)) :=
    lane_eq_mix _ _ _ _ (fun _ => operand_value b _)
  simp only [lane] at eq
  rw [portFast,operandA,operandB,eq (fun s => (Plan.build s).a),eq (fun s => (Plan.build s).b)]
  rfl

end Aux

def Body.fastResiduals (p : Body R) (z : Lane R 32) : List R :=
  p.row.validate ++ Aux.portFast p.row.initial p.row.old p.aux z ++ (p.portWires z).outputsFast p.row

@[csimp] theorem Body.compiled : @Body.portResiduals = @Body.fastResiduals := by
  funext R _ p z
  rw [Body.fastResiduals,Aux.portFast_eq,Wires.outputs_eq]
  rfl

end Uxn.ZK.Proof.Universal.Cpu

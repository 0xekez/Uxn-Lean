import ZKVM.Proof.Universal.Cpu.Transition

namespace Uxn.ZK.Proof.Universal.Cpu
open Air
variable {R : Type} [CommRing R]

theorem Tests.count (b : Tests.Bytes R) (w : Tests.Columns R) :
    (residuals b w).length = 120 := by
  simp only [residuals,ZeroTest.residuals,Scan.residuals,List.length_flatMap,List.length_ofFn]
  rfl

private def requires : Shape → Nat
  | .ordinary op _ => if op = .deo ∨ op = .jcn then 3 else 2
  | .jcnTaken _ => 3
  | .deo _ .plain => 8
  | .deo _ _ => 3
  | .jci _ => 2
  | _ => 1

private theorem req_length (short : R) (u : Decode.Columns R) (t : Tests.Columns R)
    (s : Shape) : (Select.req short u t s).length = requires s := by
  cases s with
  | ordinary op => cases op <;> rfl
  | deo _ d => cases d <;> rfl
  | _ => rfl

theorem Select.count (b : Tests.Bytes R) (w : Select.Columns R) :
    (residuals b w).length = 400 := by
  simp only [residuals,List.length_append,Decode.count,Tests.count,Shape.residuals,
    List.length_cons,List.length_flatMap,List.length_map,req_length]
  rfl

theorem Stack.count (r : Registers R) (ret keep : R) (w : Stack.Columns R) :
    (residuals r ret keep w).length = 272 := by
  simp only [residuals,Add.residuals,Scan.residuals,equal,List.length_flatMap,List.length_append,
    List.length_ofFn]
  rfl

theorem Address.count (pc : Lane R 16) (b : Tests.Bytes R) (w : Address.Columns R) :
    (residuals pc b w).length = 136 := by
  simp only [residuals,Add.residuals,Scan.residuals,List.length_flatMap,List.length_append,
    List.length_ofFn]
  rfl

theorem Row.validate_count (x : Row R) : x.validate.length = 201 := by
  simp only [validate,List.length_append,Registers.validate_count,List.length_flatMap,
    bitChecks,List.length_ofFn]
  rfl

theorem Wires.outputs_count (q : Wires R) (x : Row R) :
    (q.outputs x).length = 534 := by
  simp only [outputs,List.length_append,List.length_flatMap,Slot.checks_count,
    Retirement.checks_count]
  rfl

end Uxn.ZK.Proof.Universal.Cpu

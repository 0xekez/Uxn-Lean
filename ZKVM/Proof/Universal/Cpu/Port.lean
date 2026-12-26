import ZKVM.Proof.Universal.Cpu.PortAlu
import ZKVM.Proof.Universal.Cpu.TransitionDegree

namespace Uxn.ZK.Proof.Universal.Cpu.Body
open Air Polynomial
variable {R : Type} {d : Nat}

def setProduct (p : Body R) (w : Air.Mul.Columns R 16) : Body R :=
  ⟨p.row,p.aux.setProduct w⟩

variable [CommRing R]

def portResiduals (p : Body R) (z : Lane R 32) : List R :=
  p.row.validate ++ Aux.port p.row.initial p.row.old p.aux z ++ (p.portWires z).outputs p.row

theorem port_iff (p : Body R) :
    Vanish p.residuals ↔
    Vanish (Air.Mul.residuals p.aux.a p.aux.alu.mul.factor p.aux.alu.mul.aux.product) ∧
    Vanish (p.portResiduals p.aux.product) := by
  simp only [residuals,portResiduals,vanish_append,Aux.port_iff]
  exact ⟨fun ⟨⟨r,m,a⟩,o⟩ => ⟨m,⟨r,a⟩,o⟩,fun ⟨m,⟨r,a⟩,o⟩ => ⟨⟨r,m,a⟩,o⟩⟩

theorem port_setProduct (p : Body R) (w : Air.Mul.Columns R 16) (z : Lane R 32) :
    (p.setProduct w).portResiduals z = p.portResiduals z := rfl

theorem port_combine (p : Body R) (w : Air.Mul.Columns R 16) (z : Lane R 32)
    (h : z = Air.Mul.output p.aux.a p.aux.alu.mul.factor w)
    (hm : Vanish (Air.Mul.residuals p.aux.a p.aux.alu.mul.factor w)) :
    Vanish (p.portResiduals z) ↔ Vanish (p.setProduct w).residuals := by
  rw [port_iff,h]
  exact ⟨fun h => ⟨hm,h⟩,fun h => h.2⟩

theorem port_count (p : Body R) (z : Lane R 32) : (p.portResiduals z).length = 1925 := by
  simp [portResiduals,Row.validate_count,Aux.port_count,Wires.outputs_count]

theorem port_degree {p : Body R[X]} {z : Lane R[X] 32} (hr : p.row.Small d) (ha : p.aux.Small d)
    (hz : Bounded d z) : Quadratic d (p.portResiduals z) := by
  have hw : (p.portWires z).Small d := ⟨hr.initial,Row.old_degree hr,Aux.cleared_degree ha,hz⟩
  rw [portResiduals,quadratic_append,quadratic_append]
  exact ⟨⟨Row.validate_degree hr,Aux.port_degree hr.initial (Row.old_degree hr) ha hz⟩,
    Wires.outputs_degree hw hr⟩

theorem eval_port (t : R) (p : Body R[X]) (z : Lane R[X] 32) :
    (p.portResiduals z).map (eval t) = (p.map (eval t)).portResiduals (eval t ∘ z) := by
  simp only [portResiduals,List.map_append,Row.eval_validate,Aux.eval_port,Wires.eval_outputs,
    map,portWires,Row.old_eval,Wires.map,Aux.eval_cleared]
  rfl

end Uxn.ZK.Proof.Universal.Cpu.Body

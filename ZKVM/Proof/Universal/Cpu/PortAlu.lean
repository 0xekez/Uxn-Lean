import ZKVM.Proof.Universal.Cpu.PortArithmetic
import ZKVM.Proof.Universal.Cpu.Count

namespace Uxn.ZK.Proof.Universal.Cpu
open Air Polynomial
variable {R : Type} [CommRing R] {d : Nat}

namespace Alu

def port (div : R) (a b : Lane R 16) (w : Columns R) (z : Lane R 32) :=
  Add.residuals a (bits R 1#16) 0 w.inc ++ Add.residuals a b 0 w.add ++
  Add.residuals b (complement a) 1 w.sub ++ ZeroTest.residuals (fun i => a i + b i) w.eq ++
  equal w.both (fun i => a i * b i) ++ MulDiv.port div a b w.mul z ++
  Shift.residuals false b (lo a) w.right ++ Shift.residuals true w.right.output (hi a) w.left

theorem port_iff (div : R) (a b : Lane R 16) (w : Columns R) :
    Vanish (residuals div a b w) ↔
      Vanish (Air.Mul.residuals a w.mul.factor w.mul.aux.product) ∧
      Vanish (port div a b w (Air.Mul.output a w.mul.factor w.mul.aux.product)) := by
  simp only [residuals,port,vanish_append,MulDiv.port_iff,and_assoc]
  exact ⟨fun ⟨a,b,c,d,e,g,h⟩ => ⟨g,a,b,c,d,e,h⟩,fun ⟨g,a,b,c,d,e,h⟩ => ⟨a,b,c,d,e,g,h⟩⟩

theorem port_count (div : R) (a b : Lane R 16) (w : Columns R) (z : Lane R 32) :
    (port div a b w z).length = 350 := by
  simp only [port,Add.residuals,Scan.residuals,ZeroTest.residuals,equal,
    MulDiv.port_count,Shift.residuals,Air.Tree.residuals,List.length_append,
    List.length_ofFn,List.length_flatMap]
  rfl

theorem port_degree {div : R[X]} {a b : Lane R[X] 16} {w : Columns R[X]} {z : Lane R[X] 32}
    (hs : div.natDegree ≤ d) (ha : Bounded d a) (hb : Bounded d b) (hw : Small d w)
    (hz : Bounded d z) : Quadratic d (port div a b w z) := by
  obtain ⟨hi,hp,hm,he,hand,hmd,hr,hl⟩ := hw
  have xor : Bounded d (fun i => a i + b i) := fun i => degree_add (ha _) (hb i)
  have compl : Bounded d (complement a) := fun i => degree_sub (by simp) (ha i)
  simp only [port,quadratic_append,and_assoc]
  refine ⟨Add.degree ha (bits_degree _) (by simp) hi, Add.degree ha hb (by simp) hp,
    Add.degree hb compl (by simp) hm, ZeroTest.degree xor he,?_,MulDiv.port_degree hs ha hb hmd hz,
    Shift.degree false hb (fun _ => ha _) hr,Shift.degree true hr.2 (fun _ => ha _) hl⟩
  intro t ht
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
  exact degree_sub ((hand i).trans (Nat.le_add_right d d))
    (natDegree_mul_le.trans (Nat.add_le_add (ha i) (hb i)))

theorem eval_port (t : R) (div : R[X]) (a b : Lane R[X] 16) (w : Columns R[X]) (z : Lane R[X] 32) :
    (port div a b w z).map (eval t) =
      port (eval t div) (eval t ∘ a) (eval t ∘ b) (w.map (eval t)) (eval t ∘ z) := by
  have comp : eval t ∘ complement a = complement (eval t ∘ a) := by
    funext i
    simp [complement]
  simp only [port,List.map_append,Add.eval_residuals,ZeroTest.eval_residuals,
    Shift.eval_residuals,MulDiv.eval_port,eval_bits,comp,eval_zero,eval_one,Columns.map]
  simp only [equal,List.map_ofFn,Function.comp_def,eval_sub,eval_mul,eval_add,Shift.Columns.map,
    lo,hi]
  rfl

end Alu

namespace Aux

def port (r : Registers R) (b : Tests.Bytes R) (w : Aux R) (z : Lane R 32) : List R :=
  let weights := w.select.enabled
  Select.residuals b w.select ++
  Stack.residuals r (b 0 6) (b 0 7) w.stack ++
  Address.residuals r.pc b w.address ++
  equal w.a (mix weights fun s => operand b (Plan.build s).a) ++
  equal w.b (mix weights fun s => operand b (Plan.build s).b) ++
  Alu.port (Select.division w.select) w.a w.b w.alu z

theorem port_iff (r : Registers R) (b : Tests.Bytes R) (w : Aux R) :
    Vanish (residuals r b w) ↔
      Vanish (Air.Mul.residuals w.a w.alu.mul.factor w.alu.mul.aux.product) ∧
      Vanish (port r b w w.product) := by
  simp only [residuals,port,vanish_append,Alu.port_iff]
  exact and_left_comm

theorem port_count (r : Registers R) (b : Tests.Bytes R) (w : Aux R) (z : Lane R 32) :
    (port r b w z).length = 1190 := by
  simp [port,Select.count,Stack.count,Address.count,equal,Alu.port_count]

theorem port_degree {r : Registers R[X]} {b : Tests.Bytes R[X]} {w : Aux R[X]} {z : Lane R[X] 32}
    (hr : r.Small d) (hb : ∀ i, Bounded d (b i)) (hw : Small d w) (hz : Bounded d z) :
    Quadratic d (port r b w z) := by
  simp only [port,quadratic_append,and_assoc]
  exact ⟨Select.degree hb hw.select,Stack.degree hr (hb _ _) (hb _ _) hw.stack,
    Address.degree hr.pc hb hw.address,
    equal_degree (bound_raise hw.a) (mix_degree hw.select.2.2 (fun _ => operand_degree hb _)),
    equal_degree (bound_raise hw.b) (mix_degree hw.select.2.2 (fun _ => operand_degree hb _)),
    Alu.port_degree (degree_add (hw.select.2.2 _) (hw.select.2.2 _)) hw.a hw.b hw.alu hz⟩

theorem eval_port (t : R) (r : Registers R[X]) (b : Tests.Bytes R[X]) (w : Aux R[X]) (z : Lane R[X] 32) :
    (port r b w z).map (eval t) =
      port (r.map (eval t)) (fun i => eval t ∘ b i) (w.map (eval t)) (eval t ∘ z) := by
  simp only [port,List.map_append,Select.eval_residuals,Stack.eval_residuals,
    Address.eval_residuals,eval_equal,eval_mix,eval_operand,Alu.eval_port,Select.division,eval_add]
  rfl

end Aux
end Uxn.ZK.Proof.Universal.Cpu

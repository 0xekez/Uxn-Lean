import ZKVM.Proof.Universal.Cpu.PortBase

namespace Uxn.ZK.Proof.Universal.Cpu.Air.MulDiv
open Polynomial
variable {R : Type} [CommRing R] {d : Nat}

def port (div : R) (a b : Lane R 16) (w : Columns R 16) (z : Lane R 32) :=
  bitChecks w.factor ++ bitChecks w.remainder ++
  Add.residuals z (Mul.pad 0 w.remainder) 0 w.aux.plus ++
  Add.residuals w.remainder (complement a) 1 w.aux.cmp ++
  ZeroTest.residuals a w.aux.zero ++ [w.aux.divideByZero - div * w.aux.zero 15] ++
  gate (1-div) w.factor b ++ gate (1-div) w.remainder (fun _ => 0) ++
  gate div (Add.output z (Mul.pad 0 w.remainder) 0 w.aux.plus) (Mul.pad 0 b) ++
  gate w.aux.divideByZero w.factor (fun _ => 0) ++
  [div * (w.aux.cmp 15 - w.aux.zero 15)]

theorem port_iff (div : R) (a b : Lane R 16) (w : Columns R 16) :
    Vanish (residuals div a b w) ↔
      Vanish (Mul.residuals a w.factor w.aux.product) ∧
      Vanish (port div a b w (Mul.output a w.factor w.aux.product)) := by
  simp only [residuals,aux,rules,port,vanish_append,and_assoc]
  exact ⟨fun ⟨a,b,c,d⟩ => ⟨c,a,b,d⟩,fun ⟨c,a,b,d⟩ => ⟨a,b,c,d⟩⟩

theorem port_count (s : R) (a b : Lane R 16) (w : Columns R 16) (z : Lane R 32) :
    (port s a b w z).length = 178 := by
  simp only [port,bitChecks,List.length_append,List.length_ofFn,
    Add.residuals,Scan.residuals,ZeroTest.residuals,gate,List.length_cons,List.length_nil]

theorem port_degree {s : R[X]} {a b : Lane R[X] 16} {w : Columns R[X] 16} {z : Lane R[X] 32}
    (hs : s.natDegree ≤ d) (ha : Bounded d a) (hb : Bounded d b) (hw : Small d w)
    (hp : Bounded d z) : Quadratic d (port s a b w z) := by
  obtain ⟨hf,hr,_,hc,hcmp,hz,ht⟩ := hw
  have hnot : (1-s).natDegree ≤ d := degree_sub (by simp) hs
  have zero : Bounded d (n := 16) (R := R) (fun _ => 0) := by intro i; simp
  have one : (1 : R[X]).natDegree ≤ d := by simp
  have comp : Bounded d (complement a) := fun i => degree_sub one (ha i)
  have sum := Add.output_degree hp (Mul.pad_degree 0 hr) (by simp : (0 : R[X]).natDegree ≤ d) hc
  simp only [port,quadratic_append,and_assoc]
  refine ⟨bitChecks_degree hf,bitChecks_degree hr,Add.degree hp (Mul.pad_degree 0 hr) (by simp) hc,
    Add.degree hr comp one hcmp,ZeroTest.degree ha hz,?_,gate_degree hnot hf hb,
    gate_degree hnot hr zero,gate_degree hs sum (Mul.pad_degree 0 hb),gate_degree ht hf zero,?_⟩
  · intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact degree_sub (ht.trans (Nat.le_add_right d d))
      (natDegree_mul_le.trans (Nat.add_le_add hs (hz _)))
  · intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact natDegree_mul_le.trans (Nat.add_le_add hs (degree_sub (hcmp _) (hz _)))

theorem eval_port (t : R) (s : R[X]) (a b : Lane R[X] 16) (w : Columns R[X] 16) (z : Lane R[X] 32) :
    (port s a b w z).map (eval t) =
    port (eval t s) (eval t ∘ a) (eval t ∘ b) (w.map (eval t)) (eval t ∘ z) := by
  have comp : eval t ∘ complement a = complement (eval t ∘ a) := by
    funext i
    simp [complement]
  have zero : eval t ∘ (fun _ : Fin 16 => (0 : R[X])) = fun _ => 0 := by
    funext i
    simp
  have pad (x : Lane R[X] 16) : eval t ∘ (Mul.pad 0 x : Lane R[X] 32) =
      Mul.pad 0 (eval t ∘ x) := Mul.eval_pad t 0 x
  simp only [port,Columns.map,List.map_append,List.map_cons,List.map_nil,
    comp,zero,pad,bitChecks_eval,Add.eval_residuals,Add.eval_output,
    ZeroTest.eval_residuals,eval_gate,eval_sub,eval_mul,eval_zero,eval_one,Function.comp_apply]

end Uxn.ZK.Proof.Universal.Cpu.Air.MulDiv

import ZKVM.Proof.Universal.Cpu.Transition
import ZKVM.Proof.Universal.Cpu.RouteDegree
import ZKVM.Proof.Universal.Cpu.RouteEval

namespace Uxn.ZK.Proof.Universal.Cpu
open Air Polynomial
variable {R : Type} [CommRing R] {d : Nat}

private theorem raise {x : R[X]} (h : x.natDegree ≤ d) : x.natDegree ≤ d+d :=
  h.trans (Nat.le_add_right d d)

theorem Slot.raise_degree {p : Slot R[X]} (h : p.Small d) : p.Small (d+d) :=
  ⟨raise h.active,bound_raise h.addr,bound_raise h.old,bound_raise h.new⟩

private theorem mux_degree {s : R[X]} {x y : Lane R[X] 8} (hs : s.natDegree ≤ d)
    (hx : Bounded d x) (hy : Bounded d y) : Bounded (d+d) (Stack.mux s x y) :=
  fun i => degree_add (raise (hx i))
    (natDegree_mul_le.trans (Nat.add_le_add hs (degree_sub (hy i) (hx i))))

theorem orient_degree {s : R[X]} {p : Retirement R[X]}
    (hs : s.natDegree ≤ d) (h : p.Small d) : (orient s p).Small (d+d) :=
  ⟨⟨bound_raise h.state.pc,mux_degree hs h.state.wsp h.state.rsp,
      mux_degree hs h.state.rsp h.state.wsp,bound_raise h.state.vector,raise h.state.named,
      bound_raise h.state.name,bound_raise h.state.length⟩,
    raise h.brk,raise h.stdout,raise h.stderr,bound_raise h.value⟩

private theorem eval_mux (t : R) (s : R[X]) (x y : Lane R[X] 8) :
    eval t ∘ Stack.mux s x y = Stack.mux (eval t s) (eval t ∘ x) (eval t ∘ y) := by
  funext i
  simp only [Stack.mux,Function.comp_apply,eval_add,eval_mul,eval_sub]

theorem eval_orient (t : R) (s : R[X]) (p : Retirement R[X]) :
    (orient s p).map (eval t) = orient (eval t s) (p.map (eval t)) := by
  simp only [orient,Retirement.map,Registers.map,eval_mux]

namespace Wires

theorem packet_degree {q : Wires R[X]} (h : q.Small d) (i : Fin 13) :
    (q.packet i).Small (d+d) :=
  Slot.project_degree (v := fun s => q.slots (Plan.build s) i) h.aux.select.2.2
    (fun s => slots_degree h (Plan.build s) i)

theorem result_degree {q : Wires R[X]} (h : q.Small d) : q.result.Small (d+d) :=
  Retirement.project_degree (v := fun s => q.after (Plan.build s)) h.aux.select.2.2
    (fun s => after_degree h (Plan.build s))

theorem outputs_degree {q : Wires R[X]} {x : Row R[X]} (h : q.Small d) (hx : x.Small d) :
    Quadratic d (q.outputs x) := by
  rw [outputs,quadratic_append]
  refine ⟨?_,Retirement.checks_degree (orient_degree (h.b 0 6) hx.final) (result_degree h)⟩
  intro p hp
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hp
  exact Slot.checks_degree (Slot.raise_degree (hx.slots i)) (packet_degree h i) p hi

variable (t : R) (q : Wires R[X])

theorem eval_packet (i : Fin 13) :
    (q.packet i).map (eval t) = (q.map (eval t)).packet i := by
  simp only [packet,Slot.eval_project,eval_slots]
  rfl

theorem eval_result : q.result.map (eval t) = (q.map (eval t)).result := by
  simp only [result,Retirement.eval_project,eval_after]
  rfl

theorem eval_outputs (x : Row R[X]) :
    (q.outputs x).map (eval t) = (q.map (eval t)).outputs (x.map (eval t)) := by
  simp only [outputs,List.map_append,List.map_flatMap,Slot.eval_checks,eval_packet,
    Retirement.eval_checks,eval_orient,eval_result]
  rfl

end Wires

end Uxn.ZK.Proof.Universal.Cpu

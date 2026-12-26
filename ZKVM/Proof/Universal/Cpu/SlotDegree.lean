import ZKVM.Proof.Universal.Cpu.SlotBlend

namespace Uxn.ZK.Proof.Universal.Cpu.SlotRouter
open Cpu.Air Polynomial
variable {R S : Type} {d k : Nat}

theorem slot_map (g : R → S) (u : Slot R) :
    Slot.layout.symm (u.map g) = g ∘ Slot.layout.symm u := by
  apply Slot.layout.injective
  rw [Equiv.apply_symm_apply]
  change _ = Slot.read _
  rw [Slot.read_map,Slot.read,Equiv.apply_symm_apply]

section
variable [CommRing R]

private theorem append_small {n m : Nat} {a : Lane R[X] n} {b : Lane R[X] m}
    (h : Bounded d a) (g : Bounded d b) : Bounded d (Fin.append a b) := by
  intro i
  cases i using Fin.addCases with
  | left i => rw [Fin.append_left]; exact h _
  | right i => rw [Fin.append_right]; exact g _

theorem slot_small {u : Slot R[X]} (h : u.Small d) : Bounded d (Slot.layout.symm u) :=
  append_small (a := fun _ : Fin 1 => u.active) (fun _ => h.active)
    (append_small h.addr (append_small h.old h.new))

private theorem addr_small {s : R[X]} (h : s.natDegree ≤ d) (port : Byte) :
    Bounded d (addr s port) := by
  intro i
  unfold addr
  split
  · exact h
  · simp

theorem first_small {s : Signals R[X]} (h : s.Small d) : (first s).Small d :=
  ⟨degree_add h.delivering h.polling,fun i => degree_add
      (addr_small h.delivering _ i) (addr_small h.polling _ i),
    fun i => degree_add (h.oldRead i) (h.status i),
    fun i => degree_add (h.value i) (h.status i)⟩

theorem second_small {s : Signals R[X]} (h : s.Small d) : (second s).Small d :=
  ⟨h.delivering,addr_small h.delivering _,h.oldType,h.kind⟩

theorem combine_degree {s : Signals R[X]} {u : Lane R[X] 34} {lo hi : R[X]}
    (h : s.Small d) (hu : Bounded d u) (hl : lo.natDegree ≤ d) (hh : hi.natDegree ≤ d) :
    Bounded (d+d) (combine s u lo hi) := by
  have mul {x y : R[X]} (hx : x.natDegree ≤ d) (hy : y.natDegree ≤ d) :
      (x*y).natDegree ≤ d+d := natDegree_mul_le.trans (Nat.add_le_add hx hy)
  intro i
  exact degree_add (degree_add (mul h.evaluating (hu i)) (mul hl (slot_small (first_small h) i)))
    (mul hh (slot_small (second_small h) i))

theorem eval_first (t : R) (s : Signals R[X]) : (first s).map (eval t) = first (s.map (eval t)) := by
  simp [first,Slot.map,Signals.map,Function.comp_def,addr,apply_ite (eval t)]

theorem eval_second (t : R) (s : Signals R[X]) : (second s).map (eval t) = second (s.map (eval t)) := by
  simp [second,Slot.map,Signals.map,Function.comp_def,addr,apply_ite (eval t)]
  rfl

theorem eval_combine (t : R) (s : Signals R[X]) (u : Lane R[X] 34) (lo hi : R[X]) :
    eval t ∘ combine s u lo hi = combine (s.map (eval t)) (eval t ∘ u) (eval t lo) (eval t hi) := by
  funext i
  simp only [combine,← eval_first,← eval_second,slot_map,Function.comp_apply,eval_mul,eval_add]
  rfl

end
end Uxn.ZK.Proof.Universal.Cpu.SlotRouter

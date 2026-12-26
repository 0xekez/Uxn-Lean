import ZKVM.Proof.Universal.Cpu.Stack
namespace Uxn.ZK.Proof.Universal.Cpu
open Air Polynomial Layout
variable {R S : Type} {n d : Nat}

structure Registers.Small [CommRing R] (d : Nat) (r : Registers R[X]) : Prop where
  pc : Bounded d r.pc
  wsp : Bounded d r.wsp
  rsp : Bounded d r.rsp
  vector : Bounded d r.vector
  named : r.named.natDegree ≤ d
  name : Bounded d r.name
  length : Bounded d r.length

theorem bits_degree [CommRing R] (x : BitVec n) : Bounded d (bits R[X] x) := by
  intro i
  unfold bits liftBit
  split <;> simp

theorem eval_bits [CommRing R] (t : R) (x : BitVec n) :
    eval t ∘ bits R[X] x = bits R x := by
  funext i
  simp [bits,liftBit,apply_ite (eval t)]

namespace Stack

def layout : Layout R 272 (Columns R) :=
  (pair (word 8) (pair (block 13 (word 8)) (pair (block 13 (word 8)) (block 7 (word 8))))).trans
    ⟨fun ⟨a,b,c,e⟩ => ⟨a,b,c,e⟩,fun w => (w.source,w.carry,w.weighted,w.otherCarry),
      fun _ => rfl,fun _ => rfl⟩

def Columns.map (g : R → S) (w : Columns R) : Columns S :=
  ⟨g ∘ w.source,fun i => g ∘ w.carry i,fun i => g ∘ w.weighted i,fun i => g ∘ w.otherCarry i⟩

structure Small [CommRing R] (d : Nat) (w : Columns R[X]) : Prop where
  source : Bounded d w.source
  carry : ∀ i, Bounded d (w.carry i)
  weighted : ∀ i, Bounded d (w.weighted i)
  otherCarry : ∀ i, Bounded d (w.otherCarry i)

theorem layout_map (g : R → S) (p : Lane R 272) : layout (g ∘ p) = (layout p).map g := rfl

theorem layout_small [CommRing R] {p : Lane R[X] 272} (h : Bounded d p) : Small d (layout p) :=
  ⟨fun _ => h _,fun _ _ => h _,fun _ _ => h _,fun _ _ => h _⟩

section
variable [CommRing R] {r : Registers R[X]} {w : Columns R[X]}

theorem position_degree (hw : Small d w) (i : Fin 13) : Bounded d (position w i) :=
  Add.output_degree hw.source (bits_degree _) (by simp) (hw.carry i)

theorem push_degree (hw : Small d w) (p i : Nat) : Bounded d (push w p i) :=
  fun j => degree_add (degree_sub (position_degree hw _ j) (hw.weighted _ _)) (hw.weighted _ _)

theorem pop_degree (hw : Small d w) (i : Nat) : Bounded d (pop w i) := position_degree hw _

theorem other_degree (hr : r.Small d) (hw : Small d w) : Bounded d (other r w) :=
  fun j => degree_sub (degree_add (hr.wsp j) (hr.rsp j)) (hw.source j)

theorem opposite_degree (hr : r.Small d) (hw : Small d w) (i : Nat) :
    Bounded d (opposite r w i) :=
  Add.output_degree (other_degree hr hw) (bits_degree _) (by simp) (hw.otherCarry _)

theorem degree {ret keep : R[X]} (hr : r.Small d) (hret : ret.natDegree ≤ d)
    (hk : keep.natDegree ≤ d) (hw : Small d w) : Quadratic d (residuals r ret keep w) := by
  rw [residuals,quadratic_append,quadratic_append]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact degree_sub ((hw.source i).trans (Nat.le_add_right d d))
      (degree_add ((hr.wsp i).trans (Nat.le_add_right d d))
        (natDegree_mul_le.trans (Nat.add_le_add hret (degree_sub (hr.rsp _) (hr.wsp _)))))
  · intro x hx
    obtain ⟨j,_,m⟩ := List.mem_flatMap.mp hx
    apply quadratic_append.mpr _ _ m
    refine ⟨Add.degree hw.source (bits_degree _) (by simp) (hw.carry j),?_⟩
    intro y hy
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy
    exact degree_sub ((hw.weighted j i).trans (Nat.le_add_right d d))
      (natDegree_mul_le.trans (Nat.add_le_add hk (position_degree hw j i)))
  · intro x hx
    obtain ⟨j,_,m⟩ := List.mem_flatMap.mp hx
    exact Add.degree (other_degree hr hw) (bits_degree _) (by simp) (hw.otherCarry j) _ m

theorem eval_other (t : R) (r : Registers R[X]) (w : Columns R[X]) :
    eval t ∘ other r w = other (r.map (eval t)) (w.map (eval t)) := by
  funext i
  simp [other,Columns.map,Registers.map]

theorem eval_position (t : R) (w : Columns R[X]) (i : Fin 13) :
    eval t ∘ position w i = position (w.map (eval t)) i := by
  rw [position,Add.eval_output,eval_bits,eval_zero]
  rfl

theorem eval_push (t : R) (w : Columns R[X]) (p i : Nat) :
    eval t ∘ push w p i = push (w.map (eval t)) p i := by
  funext j
  simp only [push,Function.comp_apply,eval_add,eval_sub]
  rw [show eval t (position w (offset p i) j) = _ from congrFun (eval_position t w (offset p i)) j]
  rfl

theorem eval_opposite (t : R) (r : Registers R[X]) (w : Columns R[X]) (i : Nat) :
    eval t ∘ opposite r w i = opposite (r.map (eval t)) (w.map (eval t)) i := by
  rw [opposite,Add.eval_output,eval_bits,eval_other,eval_zero]
  rfl

theorem eval_residuals (t : R) (r : Registers R[X]) (ret keep : R[X]) (w : Columns R[X]) :
    (residuals r ret keep w).map (eval t) =
    residuals (r.map (eval t)) (eval t ret) (eval t keep) (w.map (eval t)) := by
  have pos (i : Fin 13) (j : Fin 8) : eval t (position w i j) = position (w.map (eval t)) i j :=
    congrFun (eval_position t w i) j
  simp only [residuals,List.map_append,List.map_flatMap,Add.eval_residuals,eval_bits,
    eval_other,eval_zero]
  simp only [equal,List.map_ofFn,Function.comp_def,eval_sub,eval_mul,mux,eval_add,pos]
  rfl

end
end Stack
end Uxn.ZK.Proof.Universal.Cpu

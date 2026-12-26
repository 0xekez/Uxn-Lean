import ZKVM.Proof.Universal.Formula
import ZKVM.Proof.Universal.Hom
import ZKVM.Proof.Universal.ControllerPorts

namespace Uxn.ZK.Proof.Universal.GateMachine
open Compute Arithmetic Geometry AdjacentAir Proximity
open Uxn.ZK.Proof.Domain (Known)

open Slots
variable {I : Type} {u : Env I} {c h : I → Nat} {k l m : Nat}
    {j : (i : I) → Fin (h i+1)} {t : (i : I) → Scalar (c i) (h i)}
    {p : Site u c h j t}

abbrev LocalRows (c h : I → Nat) (k : Nat) := Rows c h (fun _ => k)

structure Staged (_ : Site u c h j t) (a : (i : I) → Kernel (c i) (h i) k l) : Prop where
  step : ∀ r : LocalRows c h k, Read u c h r →
    Known u (Producer.F c h) (fun i => (a i).step.run (t i) (r i))
  entry : ∀ r : LocalRows c h k, Read u c h r →
    Known u (Producer.F c h) (fun i => (a i).entry.run (t i) (r i))
  exit : ∀ r : LocalRows c h k, Read u c h r →
    Known u (Producer.F c h) (fun i => (a i).exit.run (t i) (r i))
  input : ∀ r : LocalRows c h k, Read u c h r →
    Known u (Producer.F c h) (fun i => List.ofFn ((a i).input.run (r i)))
  output : ∀ r : LocalRows c h k, Read u c h r →
    Known u (Producer.F c h) (fun i => List.ofFn ((a i).output.run (r i)))

theorem append_ports {a : LocalRows c h l} {b : LocalRows c h m}
    (x : Read u c h a) (y : Read u c h b) :
    Read u c h (fun i => Fin.append (a i) (b i)) :=
  (x.append y).eq fun _ => (Controller.Grid.words_append _ _).symm

theorem Staged.join {a : (i : I) → Kernel (c i) (h i) k l}
    {b : (i : I) → Kernel (c i) (h i) k m} (sa : Staged p a) (sb : Staged p b) :
    Staged p (fun i => Cpu.PageUnit.join (a i) (b i)) where
  step r hr := (sa.step r hr).append (sb.step r hr)
  entry r hr := (sa.entry r hr).append (sb.entry r hr)
  exit r hr := (sa.exit r hr).append (sb.exit r hr)
  input r hr := append_ports (sa.input r hr) (sb.input r hr)
  output r hr := append_ports (sa.output r hr) (sb.output r hr)

theorem Staged.checked {a : (i : I) → Kernel (c i) (h i) k l} (sa : Staged p a) :
    Checked p (fun i => (a i).air) := by
  intro r s left right
  refine Known.cases p.index.zero ?_ ?_
  · let yes := fun i => ((j i).val == 0) = true
    have same := (sa.step r left).append
      (((sa.entry r left).scale p.ready (p.mark 0)).append ((sa.exit r left).scale p.ready (p.mark 15)))
    refine (same.pull ((Compute.Access.id u).on yes)).eq ?_
    intro i
    change _ = (a i.val).run (j i.val) _ _ _
    rw [show j i.val = 0 from Fin.ext (eq_of_beq i.property),Kernel.run,Fin.cases_zero]
    rfl
  · let no := fun i => ((j i).val == 0) = false
    let b : (i : Subtype no) → Fin (h i.val) := fun i =>
      ⟨(j i.val).val-1,by have ne := ne_of_beq_false i.property; have := (j i.val).isLt; omega⟩
    have keys := (Compute.Access.id u).on no
    have idx : Count _ (fun i => (b i).val) := p.index.pred.pull keys
    have result := link (a := b) (p.pull keys) idx
      ((sa.output r left).pull keys) ((sa.input s right).pull keys)
    have eq (i : Subtype no) : j i.val = (b i).succ := by
      have ne := ne_of_beq_false i.property
      exact Fin.ext (by simp only [Fin.val_succ,b]; omega)
    refine Known.cases (idx.lt (Count.const _ 4)) ?_ ?_
    · refine (result.pull ((Compute.Access.id _).on _)).eq ?_
      intro i
      change _ = (a i.val.val).run (j i.val.val) _ _ _
      rw [eq i.val,Kernel.run,Fin.cases_succ,if_pos (of_decide_eq_true i.property)]
      rfl
    · refine (Known.none _ _).eq ?_
      intro i
      change _ = (a i.val.val).run (j i.val.val) _ _ _
      rw [eq i.val,Kernel.run,Fin.cases_succ,if_neg (of_decide_eq_false i.property)]

theorem picks (p : Site u c h j t) {r : LocalRows c h k} (data : Read u c h r)
    (which : Fin l → Fin k) : Read u c h (fun i => r i ∘ which) :=
  lanes p.ready (wires p.ready data ∘ which)

theorem mux (p : Site u c h j t) (x : Fin 16 → LocalRows c h k) (y : LocalRows c h k)
    (hx : ∀ a, Read u c h (x a)) (hy : Read u c h y) :
    Known u (Producer.F c h) (fun i =>
      let marks := Vector.ofFn fun a => Slots.mark (c i) (h i) a (t i)
      List.ofFn fun m => y i m - ∑ a : Fin 16, marks[a.val] * x a i m) := by
  let z : Fin 16 → Term p.ready := fun a => ⟨_,p.mark a⟩
  have q := lanes p.ready (fun m : Fin k =>
    wires p.ready hy m - ∑ a : Fin 16, z a * wires p.ready (hx a) m)
  refine q.eq ?_
  intro i
  simp only [Function.comp_def,map_sub,map_sum,map_mul,Vector.getElem_ofFn]
  rfl

end Uxn.ZK.Proof.Universal.GateMachine

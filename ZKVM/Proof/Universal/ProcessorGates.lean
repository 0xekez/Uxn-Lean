import ZKVM.Proof.Universal.ProductMachine

namespace Uxn.ZK.Proof.Universal.GateMachine
open Compute Arithmetic Geometry AdjacentAir Proximity
open Uxn.ZK.Proof.Domain (Known)

open Slots
variable {I : Type} {u : Env I} {c h : I → Nat} {k l m : Nat}
    {j : (i : I) → Fin (h i+1)} {t : (i : I) → Scalar (c i) (h i)}


open Cpu Cpu.Air Cpu.Repeated Cpu.SlotRouter
variable (p : Site u c h j t)
include p

theorem body (wire : Fin 1750 → Fin k) (r : LocalRows c h k) (hr : Read u c h r) :
    Known u (Producer.F c h) (fun i =>
      (Body.read (r i ∘ wire ∘ primary)).portResiduals (r i ∘ wire ∘ z)) := by
  let v := wires p.ready hr ∘ wire
  apply (terms p.ready ((Body.read (v ∘ primary)).portResiduals (v ∘ z))).eq
  intro i
  rw [Body.hom_port,← Body.read_map _ (map_zero _)]
  rfl

set_option maxRecDepth 4096 in
theorem repeated (wire : Fin 1750 → Fin k) :
    Staged p (fun i => kernelAt wire (c i) (h i)) where
  step r hr := ((product p (multiplier.map wire)).step r hr).append (body p wire r hr)
  input r hr := append_ports ((product p (multiplier.map wire)).input r hr)
    (picks p hr (wire ∘ primary))
  output r hr := append_ports ((product p (multiplier.map wire)).output r hr)
    (picks p hr (wire ∘ primary))
  entry := (product p (multiplier.map wire)).entry
  exit := (product p (multiplier.map wire)).exit

variable (src : Fin 13 → Slot (Fin k)) (ctrl : Signals (Fin k))
  (aux : Fin 34 → Fin k) (out : Slot (Fin k))

theorem source_port (r : LocalRows c h k) (hr : Read u c h r) (a : Fin 16) :
    Read u c h (fun i => (source src (c i) (h i) a).run (r i)) := by
  by_cases ha : a.val < 13
  · simp only [source,dif_pos ha]
    exact picks p hr (Slot.layout.symm (src ⟨a.val,ha⟩))
  · apply (lanes p.ready (fun _ : Fin 34 => 0)).eq
    intro i
    simp only [source,dif_neg ha,Function.comp_def,map_zero]

theorem control_port (r : LocalRows c h k) (hr : Read u c h r) :
    Known u (Producer.F c h) (fun i => (ctrl.map (r i)).validate) := by
  apply (terms p.ready (ctrl.map (wires p.ready hr)).validate).eq
  intro i
  rw [Signals.hom_validate]
  rfl

theorem target_port (r : LocalRows c h k) (hr : Read u c h r) :
    Known u (Producer.F c h) (fun i => (target ctrl aux out (c i) (h i)).run (t i) (r i)) := by
  let v := wires p.ready hr
  let lo : Term p.ready := ⟨_,p.mark 0⟩
  let hi : Term p.ready := ⟨_,p.mark 1⟩
  apply (terms p.ready (equal (v ∘ Slot.layout.symm out)
    (combine (ctrl.map v) (v ∘ aux) lo hi))).eq
  intro i
  rw [Cpu.hom_equal,hom_combine]
  rfl

theorem router : Staged p (fun i => SlotRouter.kernel src ctrl aux out (c i) (h i)) where
  step r hr := (control_port p ctrl r hr).append
    ((GateMachine.mux p _ _ (source_port p src r hr) (picks p hr aux)).append
      (target_port p ctrl aux out r hr))
  entry _ _ := Known.none _ _
  exit _ _ := Known.none _ _
  input _ hr := picks p hr (signals.symm ctrl)
  output _ hr := picks p hr (signals.symm ctrl)

open PageUnit in
theorem processor : Checked p (fun i => Cpu.PageUnit.air (c i) (h i)) :=
  ((repeated p cpuCols).join (router p PageUnit.row.slots PageUnit.ctrl PageUnit.aux slot)).checked

end Uxn.ZK.Proof.Universal.GateMachine

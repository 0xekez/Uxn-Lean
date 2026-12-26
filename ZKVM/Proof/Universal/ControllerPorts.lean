import ZKVM.Proof.Universal.ControllerGrid
import ZKVM.Proof.Universal.Producer.Peripherals.Input

/-! Projections of the three bus packets are uniform in the cursor
width. The slot is contiguous. An argument report takes the query
bit from the output and the two cursors and payload from the input. -/
namespace Uxn.ZK.Proof.Universal.Controller.Grid
open Compute Geometry Proximity Arithmetic AdjacentAir
open Uxn.ZK.Proof.Domain (Known)
variable {I : Type} {u : Env I} {f : I → Binary} {m n p : I → Nat}

theorem words_append {R : Type} {k l : Nat} (a : Fin k → R) (b : Fin l → R) :
    List.ofFn (Fin.append a b) = List.ofFn a ++ List.ofFn b := by
  rw [List.ofFn_add]
  exact congrArg₂ (· ++ ·) (congrArg List.ofFn (funext (Fin.append_left a b)))
    (congrArg List.ofFn (funext (Fin.append_right a b)))

private theorem words_port {R : Type} {d : Nat} (w : ArgumentSlots.PortBits R d) :
    List.ofFn (ArgumentSlots.lanes.symm w) =
    [w.active] ++ (List.ofFn w.index ++ (List.ofFn w.offset ++ (List.ofFn w.value ++ [w.final]))) := by
  change List.ofFn (Fin.append (fun _ : Fin 1 => w.active) (Fin.append w.index
    (Fin.append w.offset (Fin.append w.value (fun _ : Fin 1 => w.final))))) = _
  rw [words_append,words_append,words_append,words_append]
  rfl

theorem slice {r : (i : I) → Fin (m i) → (f i).K}
    (sz : Width u f) (nknown : Count u n) (pknown : Count u p)
    (data : Known u f (fun i => List.ofFn (r i)))
    (w : (i : I) → Fin (n i) → Fin (m i)) (addr : ∀ i j, (w i j).val = p i + j.val) :
    Known u f (fun i => List.ofFn (r i ∘ w i)) := by
  refine Known.ofFn sz nknown _ ?_
  intro J z g t access idx
  exact (data.pull access).lookup (sz.pull access) (fun i => w (g i) (t i))
    (((pknown.pull access).add idx).congr (fun i => congrArg unary (addr (g i) (t i)).symm))

theorem slot_index (x : PublicInput) (j : Fin 34) :
    (first x (Cpu.Slot.layout.symm Cpu.PageUnit.slot j)).val = 1827+j.val := by
  rw [Cpu.PageUnit.slot,Equiv.symm_apply_apply]
  change 1750+(43+(34+j.val)) = _
  omega

theorem write_index (x : PublicInput) (j : Fin 10) :
    ((wires x).out.write j).val = 2148 + 6*x.logSteps + j.val := by
  let d := x.logSteps
  change 1861+(1+(Link.width d+(8+(1+(2*d+48+(17+(Link.width d+j.val))))))) = _
  rw [Link.size]
  unfold d
  omega

theorem query_index (x : PublicInput) :
    (wires x).out.query.val = 2158 + 6*x.logSteps := by
  let d := x.logSteps
  change 1861+(1+(Link.width d+(8+(1+(2*d+48+(17+(Link.width d+(10+0)))))))) = _
  rw [Link.size]
  unfold d
  omega

theorem index_index (x : PublicInput) (j : Fin x.logSteps) :
    ((wires x).now.phase.work.index j).val = 1968+j.val := by
  change 1861+(1+(81+(1+(1+(1+(1+(1+(1+(8+(8+(1+(1+(1+j.val))))))))))))) = _
  omega

theorem offset_index (x : PublicInput) (j : Fin x.logSteps) :
    ((wires x).now.phase.work.offset j).val = 1968+x.logSteps+j.val := by
  change 1861+(1+(81+(1+(1+(1+(1+(1+(1+(8+(8+(1+(1+(1+(x.logSteps+j.val)))))))))))))) = _
  omega

theorem payload_index (x : PublicInput) (j : Fin 8) :
    ((wires x).payload j).val = 1968+2*x.logSteps+j.val := by
  change 1861+(1+(Link.width x.logSteps+j.val)) = _
  rw [Link.size]
  omega

theorem final_index (x : PublicInput) :
    (wires x).final.val = 1976+2*x.logSteps := by
  change 1861+(1+(Link.width x.logSteps+(8+0))) = _
  rw [Link.size]
  omega

theorem ports {x : I → PublicInput} {y : I → PublicOutput} {c h : I → Nat}
    (sz : Width u (Producer.F c h)) (log : Count u (fun i => (x i).logSteps)) :
    Producer.Peripherals.Ports u (fun i => core (c i) (h i) (x i) (y i)) where
  slot := by
    intro J z g r access data
    simp only [core,Cpu.SlotRouter.slot_map]
    exact slice (sz.pull access) (Count.const _ 34) (Count.const _ 1827) data
      (fun i => first (x (g i)) ∘ Cpu.Slot.layout.symm Cpu.PageUnit.slot)
      (fun i j => slot_index _ j)
  writes := by
    intro J z g r access data
    exact slice (sz.pull access) (Count.const _ 10)
      ((Count.const _ 2148).add ((Count.const _ 6).mul (log.pull access))) data
      (fun i => (wires (x (g i))).out.write) (fun _ => write_index _)
  args := by
    intro J z g r access data
    let p := fun i => x (g i)
    have size := sz.pull access
    have d := log.pull access
    have idx := slice size d (Count.const _ 1968) data
      (fun i => (wires (p i)).now.phase.work.index) (fun _ => index_index _)
    have off := slice size d ((Count.const _ 1968).add d) data
      (fun i => (wires (p i)).now.phase.work.offset) (fun _ => offset_index _)
    have val := slice size (Count.const _ 8)
      ((Count.const _ 1968).add ((Count.const _ 2).mul d)) data
      (fun i => (wires (p i)).payload) (fun _ => payload_index _)
    have yes := data.lookup size (fun i => (wires (p i)).out.query)
      (((Count.const _ 2158).add ((Count.const _ 6).mul d)).congr
        (fun i => congrArg unary (query_index (p i)).symm))
    have fin := data.lookup size (fun i => (wires (p i)).final)
      (((Count.const _ 1976).add ((Count.const _ 2).mul d)).congr
        (fun i => congrArg unary (final_index (p i)).symm))
    simp only [words_port]
    exact (Known.singleton yes).append (idx.append (off.append (val.append (Known.singleton fin))))

end Uxn.ZK.Proof.Universal.Controller.Grid

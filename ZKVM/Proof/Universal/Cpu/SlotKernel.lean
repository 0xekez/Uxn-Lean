import ZKVM.Proof.Universal.Cpu.SlotDegree
import ZKVM.Proof.Universal.AdjacentAir.Slots.Kernel

namespace Uxn.ZK.Proof.Universal.Cpu.SlotRouter
open Cpu.Air AdjacentAir AdjacentAir.Slots Geometry Polynomial
variable {R : Type} {k c h : Nat}
variable (src : Fin 13 → Slot (Fin k)) (ctrl : Signals (Fin k))
  (aux : Lane (Fin k) 34) (out : Slot (Fin k))

section
variable (c h : Nat)

def source (i : Fin 16) : Port (Scalar c h) k 34 :=
  if lt : i.val < 13 then Port.pick (Slot.layout.symm (src ⟨i.val,lt⟩))
  else { run := fun _ _ => 0
         degree := fun d _ _ => ⟨fun _ => 0,fun _ => by simp,fun _ => by funext j; simp⟩ }

def controls : Block (Scalar c h) k (budget h) 2 where
  run _ r := (ctrl.map r).validate
  count := 86
  bounded _ _ := (Signals.count _).le
  degree p hp := by
    refine ⟨(ctrl.map p).validate,?_,?_⟩
    · rw [two_mul]
      exact Signals.degree (Signals.small hp ctrl)
    · intro t
      rw [Signals.eval_validate]
      rfl

def target : Block (Scalar c h) k (budget h) 2 where
  run x r := equal (r ∘ Slot.layout.symm out)
    (combine (ctrl.map r) (r ∘ aux) (mark c h 0 x) (mark c h 1 x))
  count := 34
  bounded _ _ := List.length_ofFn.le
  degree p hp := by
    obtain ⟨a,ha,ea⟩ := mark_poly c h 0
    obtain ⟨b,hb,eb⟩ := mark_poly c h 1
    refine ⟨equal (p ∘ Slot.layout.symm out) (combine (ctrl.map p) (p ∘ aux) a b),?_,?_⟩
    · rw [two_mul]
      exact equal_degree (bound_raise (fun _ => hp _))
        (combine_degree (Signals.small hp ctrl) (fun _ => hp _) ha hb)
    · intro t
      rw [eval_equal,eval_combine,ea,eb]
      rfl

/-- The only temporary wires hold a fetched CPU packet. Public slot
selectors multiply the two linear console contributions directly. -/
def kernel : Kernel c h k 43 where
  step := (controls ctrl c h).append
    ((mux c h (source src c h) (Port.pick aux)).append (target ctrl aux out c h))
  entry := Block.empty
  exit := Block.empty
  input := Port.pick (signals.symm ctrl)
  output := Port.pick (signals.symm ctrl)

theorem count : (kernel src ctrl aux out c h).air.count = 154 := rfl

end

theorem source_run (i : Fin 16) (r : Lane (Scalar c h) k) :
    (source src c h i).run r = Slot.layout.symm (select (fun j => (src j).map r) i) := by
  unfold source select
  split
  · rw [slot_map]
    rfl
  · rw [blank]

theorem target_iff (height : 4 ≤ h) (b : Page h) (i : Fin 16) (r : Lane (Scalar c h) k) :
    Vanish ((target ctrl aux out c h).run (point c h (position b i)) r) ↔
    out.map r = route (ctrl.map r) (r ∘ aux) i := by
  simp only [target,equal_iff,mark_point c height,slot_position,route,← slot_map]
  exact Slot.layout.symm_apply_eq

theorem step_iff (height : 4 ≤ h) (b : Page h) (i : Fin 16) (r : Lane (Scalar c h) k) :
    Vanish ((kernel src ctrl aux out c h).step.run (point c h (position b i)) r) ↔
    Vanish (ctrl.map r).validate ∧
    r ∘ aux = Slot.layout.symm (select (fun j => (src j).map r) i) ∧
    out.map r = route (ctrl.map r) (r ∘ aux) i := by
  simp only [kernel,Block.append,vanish_append,mux_iff height,slot_position,source_run,
    controls,target_iff ctrl aux out height,Port.pick]

theorem link_iff (r s : Lane (Scalar c h) k) :
    (kernel src ctrl aux out c h).output.run r = (kernel src ctrl aux out c h).input.run s ↔
    ctrl.map r = ctrl.map s := by
  simp only [kernel,Port.pick,← Signals.map_symm,Equiv.apply_eq_iff_eq]

end Uxn.ZK.Proof.Universal.Cpu.SlotRouter

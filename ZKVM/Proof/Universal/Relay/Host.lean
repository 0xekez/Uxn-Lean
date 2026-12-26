import ZKVM.Proof.Universal.Relay.Defs
import ZKVM.Proof.Universal.ControllerGrid

/-! Only the first four translated slots link the sixteen rows in
a CPU page. The host link continues across page boundaries. -/
namespace Uxn.ZK.Proof.Universal.Relay
open Cpu.Air AdjacentAir Geometry Controller
variable {c h k l : Nat}

private theorem page_link (p : Slots.Kernel c h k l) (i : Fin h) (t : Scalar c h)
    (r s : Lane (Scalar c h) k) :
    Vanish (p.air.run i.succ t r s) ↔
      (i.val < 4 → (Pair.mk p.input p.output).Links (Adjacent.carry c i t) r s) := by
  change Vanish (p.run i.succ t r s) ↔ _
  rw [Slots.Kernel.run,Fin.cases_succ]
  by_cases active : i.val < 4
  · rw [if_pos active,imp_iff_right active,Layout.link,vanish_ofFn]
    rfl
  · simp [active,Vanish]

private theorem host_link (v : Layout c h k l) (i : Fin h) (t : Scalar c h)
    (r s : Lane (Scalar c h) k) :
    Vanish (v.air.run i.succ t r s) ↔
      (Pair.mk v.input v.output).Links (Adjacent.carry c i t) r s := by
  change Vanish (v.run i.succ t r s) ↔ _
  rw [Layout.run,Fin.cases_succ,Layout.link,vanish_ofFn]
  rfl

private theorem pull_link {m : Nat} (p : Pair c h k l) (f : Fin k → Fin m)
    (g : Scalar c h) (r s : Lane (Scalar c h) m) :
    (p.pull f).Links g r s ↔ p.Links g (r ∘ f) (s ∘ f) := Iff.rfl

private theorem page_zero (p : Slots.Kernel c h k l) (t : Scalar c h)
    (r s : Lane (Scalar c h) k) :
    p.air.run 0 t r s = p.body.run t r := rfl

private theorem host_zero (v : Layout c h k l) (t : Scalar c h)
    (r s : Lane (Scalar c h) k) :
    v.air.run 0 t r s = v.same t r := rfl

def route (c h : Nat) (x : PublicInput) (y : PublicOutput) :
    Routing (Grid.core c h x y) 1744 (Link.width x.logSteps) where
  page := (Pair.mk (Cpu.PageUnit.kernel c h).input (Cpu.PageUnit.kernel c h).output).pull
    (Grid.first x)
  host := ⟨(Grid.layout c h x y).input,(Grid.layout c h x y).output⟩
  localZero t r s s' := by
    simp only [Grid.core,Air.append,Air.rewire,Cpu.PageUnit.air,page_zero,host_zero]
  spec i t r s := by
    simp only [Grid.core,Air.append,Air.rewire,Cpu.PageUnit.air,vanish_append,
      page_link,host_link,pull_link]

end Uxn.ZK.Proof.Universal.Relay

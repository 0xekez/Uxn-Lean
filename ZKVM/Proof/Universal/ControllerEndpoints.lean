import ZKVM.Proof.Universal.ControllerGates
import ZKVM.Proof.Universal.AdjacentAir.Peripherals.Core

/-! The enable clock is public and scores exactly one row per UXN
tick after the boot prefix. Only a subtraction is needed to pin the
claimed bit, including on an arbitrary off-domain opening. -/
namespace Uxn.ZK.Proof.Universal.Controller.Grid
open Cpu.Air AdjacentAir Geometry Polynomial
variable {c h k n d : Nat} {K : Type} [Field K]

def clock (c h : Nat) (x : PublicInput) (j : Fin k) :
    Block (Scalar c h) k (budget h) 2 where
  run t r := [r j - BootSlots.suffix c h x t * Slots.mark c h 15 t]
  count := 1
  bounded _ _ := le_rfl
  degree p low := by
    obtain ⟨u,hu,eu⟩ := BootSlots.suffix_poly c h x
    obtain ⟨v,hv,ev⟩ := Slots.mark_poly c h 15
    have small : u.natDegree ≤ budget h := by unfold budget; omega
    refine ⟨[p j - u*v],?_,?_⟩
    · rw [two_mul]
      exact List.forall_mem_singleton.mpr
        (degree_sub ((low j).trans (Nat.le_add_right ..))
          (natDegree_mul_le.trans (Nat.add_le_add small hv)))
    · intro t
      simp only [eu,ev,List.map_singleton,Function.comp_apply,eval_sub,eval_mul]

theorem clock_iff (height : 4 ≤ h) (x : PublicInput) (j : Fin k)
    (i : Fin (2^h)) (r : Lane (Scalar c h) k) :
    Vanish ((clock c h x j).run (point c h i) r) ↔
    r j = liftBit (decide (Padding.base x h ≤ i.val ∧ (Slots.slot i).val = 15)) := by
  simp only [clock,check_cons,check_nil,and_true,sub_eq_zero,BootSlots.suffix_point,
    Slots.mark_point c height]
  have eq : Slots.slot i = 15 ↔ (Slots.slot i).val = 15 := Fin.ext_iff
  by_cases a : Padding.base x h ≤ i.val <;>
    by_cases b : (Slots.slot i).val = 15 <;> simp [a,eq,b,liftBit]

def pin (w : Lane (Fin k) n) (v : Lane K n) (d : Nat) : Block K k d 1 where
  run _ r := equal (r ∘ w) v
  count := n
  bounded _ _ := List.length_ofFn.le
  degree p low := by
    refine ⟨equal (p ∘ w) (C ∘ v),?_,?_⟩
    · intro q hq
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
      rw [one_mul]
      exact degree_sub (low (w i)) (by simp)
    · intro t
      simp only [equal,List.map_ofFn,Function.comp_def,eval_sub,eval_C]

theorem pin_iff (w : Lane (Fin k) n) (v : Lane K n) (d : Nat) (t : K) (r : Lane K k) :
    Vanish ((pin w v d).run t r) ↔ r ∘ w = v := equal_iff ..

theorem pin_one (j : Fin k) (d : Nat) (t : K) (r : Lane K k) :
    Vanish ((pin (fun _ : Fin 1 => j) (fun _ => 1) d).run t r) ↔ r j = 1 := by
  rw [pin_iff]
  exact ⟨fun e => congrFun e 0,fun e => funext fun _ => e⟩

end Uxn.ZK.Proof.Universal.Controller.Grid

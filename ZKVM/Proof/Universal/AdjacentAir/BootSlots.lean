import ZKVM.Proof.Universal.AdjacentAir.BootSlots.Sparse
import ZKVM.Proof.Universal.AdjacentAir.Memory.Complete

/-! Boot and idle cells need no dedicated columns. The public prefix
is constrained directly in the CPU slot carried by the memory matrix.
The step suffix is free of boot constraints. -/
namespace Uxn.ZK.Proof.Universal.AdjacentAir.BootSlots
open Geometry Cpu.Air Adjacent Polynomial
variable {c h k : Nat} {x : PublicInput} {rs : List Sample}

def residuals (c h : Nat) (x : PublicInput) (w : Cpu.Slot (Fin k)) (t : Scalar c h)
    (r : Lane (Scalar c h) k) : List (Scalar c h) :=
  let scale := 1 - suffix c h x t
  let xs := (boot x).toArray
  let marks := weights c h xs.size t
  let columns := Cpu.Slot.layout.symm w
  List.ofFn fun i => scale * r (columns i) - weighted xs marks i

theorem residuals_eq (c h : Nat) (x : PublicInput) (w : Cpu.Slot (Fin k)) (t : Scalar c h)
    (r : Lane (Scalar c h) k) :
    residuals c h x w t r = List.ofFn (fun i =>
      (1 - suffix c h x t) * r (Cpu.Slot.layout.symm w i) -
        interpolate c h (boot x).toArray t i) := rfl

def block (c h : Nat) (x : PublicInput) (w : Cpu.Slot (Fin k)) :
    Block (Scalar c h) k (budget h) 2 where
  run := residuals c h x w
  count := 34
  bounded _ _ := List.length_ofFn.le
  degree p low := by
    obtain ⟨a,small,ev⟩ := suffix_poly c h x
    obtain ⟨q,deg,eq⟩ := interpolate_poly c h (boot x).toArray
    have gate : (1-a).natDegree ≤ budget h := degree_sub (by simp) (by unfold budget; omega)
    refine ⟨List.ofFn (fun i => (1-a) * p (Cpu.Slot.layout.symm w i) - q i),?_,?_⟩
    · intro t ht
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
      rw [two_mul]
      exact degree_sub (natDegree_mul_le.trans (Nat.add_le_add gate (low _)))
        ((deg _).trans (Nat.le_add_right _ _))
    · intro t
      rw [residuals_eq,ev,eq,List.map_ofFn]
      simp [Function.comp_def]

def layout (c h : Nat) (x : PublicInput) (w : Cpu.Slot (Fin k)) : Layout c h k 0 where
  body := block c h x w
  entry := Block.empty
  exit := Block.empty
  input := Port.pick Fin.elim0
  output := Port.pick Fin.elim0

theorem count (c h : Nat) (x : PublicInput) (w : Cpu.Slot (Fin k)) :
    (layout c h x w).air.count = 34 := rfl

theorem residuals_iff (height : bootClockBits x ≤ h) (w : Cpu.Slot (Fin k))
    (n : Fin (2^h)) (r : Lane (Scalar c h) k) :
    Vanish (residuals c h x w (point c h n) r) ↔
      (n.val < Padding.base x h → w.map r = Cpu.Slot.encode (Scalar c h) (boot x)[n.val]?) := by
  have bound : (boot x).length ≤ Padding.base x h := boot_fits height
  have size : (boot x).toArray.size ≤ 2^h :=
    (by rw [List.size_toArray]; exact bound.trans (Nat.sub_le ..))
  rw [residuals_eq,suffix_point,interpolation c _ size,List.getElem?_toArray,vanish_ofFn]
  by_cases active : n.val < Padding.base x h
  · rw [if_neg (not_le.mpr active)]
    simp only [active,true_implies,sub_zero,one_mul,sub_eq_zero]
    rw [← funext_iff]
    change (r ∘ Cpu.Slot.layout.symm w = _) ↔ _
    rw [← map_slot,encode,Equiv.apply_eq_iff_eq]
  · rw [if_pos (le_of_not_gt active),List.getElem?_eq_none (bound.trans (le_of_not_gt active)),
        inactive]
    simp [active]

theorem valid_iff (height : bootClockBits x ≤ h) (w : Cpu.Slot (Fin k)) (m : Matrix c h k) :
    (layout c h x w).air.Valid m ↔ ∀ n, n.val < Padding.base x h →
      w.map (read m n) = Cpu.Slot.encode (Scalar c h) (boot x)[n.val]? := by
  rw [Layout.valid_iff,Layout.Sequential]
  have van : Vanish ([] : List (Scalar c h)) := by simp [Vanish]
  have nop : ∀ (i : Fin (2^h)) (next : i.val+1 < 2^h),
      (layout c h x w).output.run (read m i) =
      (layout c h x w).input.run (read m ⟨i.val+1,next⟩) :=
    fun _ _ => funext fun i => Fin.elim0 i
  exact ⟨fun ok i => (residuals_iff height w i _).mp (ok.1 i),
    fun good => ⟨fun i => (residuals_iff height w i _).mpr (good i),van,van,nop⟩⟩

theorem honest (height : bootClockBits x ≤ h) {b : Memory.Before c h}
    (link : Memory.Linked b x rs) (a : Memory.After c h) :
    (layout c h x (Memory.columns h).slot).air.Valid (Fin.append b a) := by
  apply (valid_iff height _ _).mpr
  intro n lt
  have eq := ((Memory.linked_iff b a x rs).mpr link) n
  rw [Padding.prefix_at rs height n.val lt,Option.getD_some] at eq
  exact eq

theorem witness (height : bootClockBits x ≤ h) (rs : List Sample) (z : Scalar c h) :
    let t := Memory.witness c h x rs
    (layout c h x (Memory.columns h).slot).air.Valid (Fin.append t.before (t.after z)) :=
  honest height (Memory.linked c h x rs) _

end Uxn.ZK.Proof.Universal.AdjacentAir.BootSlots

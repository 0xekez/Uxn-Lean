import ZKVM.Proof.Universal.AdjacentAir.BootSlots.Region
import ZKVM.Proof.Universal.Cpu.Layout

/-! Interpolate just the non-default prefix. There is one indicator per
public write, shared by all 34 processor slot wires. No operation here
scans the memory space or the execution budget. -/
namespace Uxn.ZK.Proof.Universal.AdjacentAir.BootSlots
open Geometry Cpu.Air Adjacent Polynomial
variable {c h : Nat} {R S : Type}

def encode (R : Type) [Zero R] [One R] (a : Option Access) : Lane R 34 :=
  Cpu.Slot.layout.symm (Cpu.Slot.encode R a)

theorem inactive (R : Type) [Zero R] [One R] : encode R none = fun _ => 0 := by
  apply Cpu.Slot.layout.injective
  rw [encode,Equiv.apply_symm_apply]
  rfl

theorem map_slot (g : R → S) (s : Cpu.Slot R) :
    Cpu.Slot.layout.symm (s.map g) = g ∘ Cpu.Slot.layout.symm s := by
  apply Cpu.Slot.layout.injective
  rw [Equiv.apply_symm_apply]
  have eq : Cpu.Slot.layout (g ∘ Cpu.Slot.layout.symm s) =
      (Cpu.Slot.layout (Cpu.Slot.layout.symm s)).map g := rfl
  rw [eq,Equiv.apply_symm_apply]

def atIndex (c h i : Nat) : Scalar c h → Scalar c h :=
  selector c h h (fun j => i.testBit j.val)

theorem atIndex_point (c : Nat) (n i : Fin (2^h)) :
    atIndex c h i.val (point c h n) = if n = i then 1 else 0 := by
  change selector c h h (row h i) _ = _
  rw [point,selector_point]
  simp only [full_iff,(row_injective h).eq_iff]

def weights (c h : Nat) (n : Nat) (t : Scalar c h) :=
  Vector.ofFn fun i : Fin n => atIndex c h i.val t

def weighted [CommRing R] (xs : Array Access) (marks : Vector R xs.size) : Lane R 34 :=
  fun j => ∑ i : Fin xs.size, marks[i.val] * encode R (some xs[i.val]) j

def interpolate (c h : Nat) (xs : Array Access) (t : Scalar c h) : Lane (Scalar c h) 34 :=
  weighted xs (weights c h xs.size t)

theorem interpolation (c : Nat) (xs : Array Access) (size : xs.size ≤ 2^h) (n : Fin (2^h)) :
    interpolate c h xs (point c h n) = encode (Scalar c h) xs[n.val]? := by
  funext j
  have per (i : Fin xs.size) :
      atIndex c h i.val (point c h n) = if n.val = i.val then 1 else 0 := by
    rw [atIndex_point c n ⟨i.val,i.isLt.trans_le size⟩]
    simp [Fin.ext_iff]
  simp only [interpolate,weighted,weights,Vector.getElem_ofFn,per,ite_mul,one_mul,zero_mul]
  by_cases ok : n.val < xs.size
  · let i : Fin xs.size := ⟨n.val,ok⟩
    rw [Finset.sum_eq_single i]
    · rw [if_pos (show n.val = i.val from rfl),Array.getElem?_eq_getElem ok]
    · intro u _ ne
      exact if_neg fun eq => ne (Fin.ext eq.symm)
    · simp
  · rw [Array.getElem?_eq_none (le_of_not_gt ok),inactive]
    apply Finset.sum_eq_zero
    intro i _
    exact if_neg (show n.val ≠ i.val by omega)

theorem interpolate_small (c h : Nat) (xs : Array Access) :
    ∃ q : Lane (Scalar c h)[X] 34, (∀ j, (q j).natDegree < 2^h) ∧
      ∀ t, interpolate c h xs t = eval t ∘ q := by
  have per (i : Nat) : ∃ p : (Scalar c h)[X], p.natDegree < 2^h ∧
      ∀ t, atIndex c h i t = p.eval t := selector_poly ..
  choose p deg ev using per
  refine ⟨fun j => ∑ i : Fin xs.size,
    p i.val * C (encode (Scalar c h) (some xs[i.val]) j),?_,?_⟩
  · intro j
    apply lt_of_le_of_lt (b := 2^h - 1) _ (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos)
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_mul_C_le ..).trans (by have := deg i.val; omega)
  · intro t
    funext j
    simp [interpolate,weighted,weights,ev,eval_finsetSum]

theorem interpolate_poly (c h : Nat) (xs : Array Access) :
    ∃ q : Lane (Scalar c h)[X] 34, Bounded (budget h) q ∧
      ∀ t, interpolate c h xs t = eval t ∘ q := by
  obtain ⟨q,small,eq⟩ := interpolate_small c h xs
  exact ⟨q,fun j => by have := small j; unfold budget; omega,eq⟩

end Uxn.ZK.Proof.Universal.AdjacentAir.BootSlots

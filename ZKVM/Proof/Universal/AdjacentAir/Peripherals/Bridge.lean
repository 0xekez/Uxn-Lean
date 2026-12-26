import ZKVM.Proof.Universal.AdjacentAir.Peripherals.Wires

/-! The host supplies the argument event flag and the physical CPU
slot. CPU slots are connected only on the suffix after the boot writes,
so the processor has no obligation to simulate initialization. -/
namespace Uxn.ZK.Proof.Universal.AdjacentAir.Peripherals
open Geometry Cpu.Air Polynomial
variable {c h k n : Nat} {x : PublicInput}

def rom (c h k : Nat) (x : PublicInput) : Block (Scalar c h) k (budget h) 1 where
  run _ _ := [if x.rom.size ≤ 0xff00 then 0 else 1]
  count := 1
  bounded _ _ := le_rfl
  degree _ _ := by
    refine ⟨[C (if x.rom.size ≤ 0xff00 then (0 : Scalar c h) else 1)],?_,?_⟩
    · split_ifs <;> simp
    · intro t
      split_ifs <;> simp

def copy (c h : Nat) (x : PublicInput) (a b : Cpu.Slot (Fin n)) :
    Block (Scalar c h) n (budget h) 2 where
  run t r :=
    let scale := BootSlots.suffix c h x t
    List.ofFn fun j => scale * (r (Cpu.Slot.layout.symm a j) - r (Cpu.Slot.layout.symm b j))
  count := 34
  bounded _ _ := List.length_ofFn.le
  degree p low := by
    obtain ⟨gate,deg,ev⟩ := BootSlots.suffix_poly c h x
    refine ⟨List.ofFn (fun j =>
      gate * (p (Cpu.Slot.layout.symm a j) - p (Cpu.Slot.layout.symm b j))),?_,?_⟩
    · intro q hq
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
      rw [two_mul]
      exact natDegree_mul_le.trans
        (Nat.add_le_add (by unfold budget; omega) (degree_sub (low _) (low _)))
    · intro t
      simp [ev]

theorem copy_iff (x : PublicInput) (a b : Cpu.Slot (Fin n))
    (i : Fin (2^h)) (r : Lane (Scalar c h) n) :
    Vanish ((copy c h x a b).run (point c h i) r) ↔
      (Padding.base x h ≤ i.val → a.map r = b.map r) := by
  simp only [copy,BootSlots.suffix_point,vanish_ofFn]
  by_cases yes : Padding.base x h ≤ i.val
  · simp only [yes,if_true,one_mul,sub_eq_zero,true_implies]
    rw [← funext_iff]
    change (r ∘ Cpu.Slot.layout.symm a = r ∘ Cpu.Slot.layout.symm b) ↔ _
    rw [← BootSlots.map_slot,← BootSlots.map_slot,Equiv.apply_eq_iff_eq]
  · simp [yes]

variable (v : Core c h k x)

def memorySlot (h k : Nat) : Cpu.Slot (Fin (width h k)) :=
  (Memory.base (Fin (Memory.width h)) h id).slot.map (memWire h k)

def bridge : Layout c h (width h k) 0 where
  body :=
    (copy c h x (v.slot.map (coreWire h k)) (memorySlot h k)).append
      (ArgumentSlots.wire c h (v.args.map (coreWire h k)) (argWire h k 0))
  entry := rom c h _ x
  exit := Block.empty
  input := Port.pick Fin.elim0
  output := Port.pick Fin.elim0

theorem bridge_count : (bridge v).count = 36 := rfl

def Copied (m : Matrix c h k) (b : Memory.Before c h) :=
  ∀ i : Fin (2^h), Padding.base x h ≤ i.val →
    v.slot.map (read m i) = (Memory.fields b i).slot

def Queried (b : Before c h k) :=
  ∀ i, Vanish ((ArgumentSlots.wire c h (v.args.map (coreWire h k))
    (argWire h k 0)).run (point c h i) (read b i))

theorem bridge_valid (b : Before c h k) :
    (bridge v).air.Valid b ↔ x.rom.size ≤ 0xff00 ∧
      Copied v (b ∘ coreWire h k) (b ∘ memWire h k) ∧ Queried v b := by
  rw [Layout.valid_iff,Layout.Sequential]
  have ok : Vanish ((bridge v).entry.run (point c h (Adjacent.start h))
      (read b (Adjacent.start h))) ↔ x.rom.size ≤ 0xff00 := by
    by_cases yes : x.rom.size ≤ 0xff00 <;> simp [bridge,rom,Vanish,yes]
  rw [ok]
  constructor
  · rintro ⟨body,valid,_,_⟩
    have test i := vanish_append.mp (body i)
    exact ⟨valid,fun i => (copy_iff x _ _ i _).mp (test i).1,fun i => (test i).2⟩
  · rintro ⟨valid,slots,args⟩
    exact ⟨fun i => vanish_append.mpr ⟨(copy_iff x _ _ i _).mpr (slots i),args i⟩,
      valid,by simp [bridge,Block.empty,Vanish],fun _ _ => funext fun j => Fin.elim0 j⟩

theorem suffix_iff {m : Matrix c h k} {b : Memory.Before c h} (copy : Copied v m b)
    (height : bootClockBits x ≤ h) (rs : List Sample) :
    v.SuffixLinked m height rs ↔ BootSlots.SuffixLinked b height rs := by
  have eq (n : Fin x.steps) (j : Fin 16) :=
    copy (BootSlots.index height n j) (Nat.le_add_right _ _)
  simp only [Core.SuffixLinked,BootSlots.SuffixLinked,eq]

theorem copied_of_links {m : Matrix c h k} {b : Memory.Before c h}
    {height : bootClockBits x ≤ h} {rs : List Sample}
    (core : v.SuffixLinked m height rs) (mem : BootSlots.SuffixLinked b height rs) :
    Copied v m b := by
  intro i ge
  let t := i.val - Padding.base x h
  let n : Fin x.steps := ⟨t/16,by
    have := Padding.capacity height
    unfold t
    unfold Padding.base at ge ⊢
    omega⟩
  let j : Fin 16 := ⟨t%16,by omega⟩
  have same : i = BootSlots.index height n j := Fin.ext (by simp [BootSlots.index,n,t,j]; omega)
  rw [same,core,mem]

end Uxn.ZK.Proof.Universal.AdjacentAir.Peripherals

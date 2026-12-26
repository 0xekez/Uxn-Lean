import ZKVM.Proof.Universal.AdjacentAir.BootSlots

/-! Split physical slot linkage into the public prefix and exactly
sixteen slot equalities per public tick. -/
namespace Uxn.ZK.Proof.Universal.AdjacentAir.BootSlots
open Geometry Cpu.Air
variable {c h : Nat} {x : PublicInput} {rs : List Sample}

def index (height : bootClockBits x ≤ h) (n : Fin x.steps) (j : Fin 16) : Fin (2^h) :=
  ⟨Padding.base x h + (16*n.val+j.val),by
    have := Padding.capacity height
    unfold Padding.base
    omega⟩

def SuffixLinked (b : Memory.Before c h) (height : bootClockBits x ≤ h) (rs : List Sample) :=
  ∀ (n : Fin x.steps) (j : Fin 16), (Memory.fields b (index height n j)).slot =
    Cpu.Slot.encode (Scalar c h) (rs[n.val]?.bind (fun r => r.accesses[j.val]?))

theorem suffix_iff (b : Memory.Before c h) (height : bootClockBits x ≤ h)
    (fits : Padding.Fits x rs) :
    SuffixLinked b height rs ↔ ∀ i : Fin (2^h), Padding.base x h ≤ i.val →
      (Memory.fields b i).slot =
        Cpu.Slot.encode (Scalar c h) ((Padding.schedule x h rs)[i.val]?.getD none) := by
  have eq (n : Fin x.steps) (j : Fin 16) :
      (Padding.schedule x h rs)[(index height n j).val]?.getD none =
        rs[n.val]?.bind (fun r => r.accesses[j.val]?) := by
    rw [index,Padding.scheduled_at height fits]
    rfl
  constructor
  · intro links i ge
    let t := i.val - Padding.base x h
    let n : Fin x.steps := ⟨t/16,by
      have := Padding.capacity height
      unfold t; unfold Padding.base at ge ⊢
      omega⟩
    let j : Fin 16 := ⟨t%16,by omega⟩
    have same : i = index height n j := Fin.ext (by simp [index,n,t,j]; omega)
    rw [same,eq]
    exact links n j
  · intro links n j
    rw [← eq]
    exact links _ (by unfold index; simp)

theorem linked_iff (b : Memory.Before c h) (a : Memory.After c h)
    (height : bootClockBits x ≤ h) (fits : Padding.Fits x rs) :
    Memory.Linked b x rs ↔
      (layout c h x (Memory.columns h).slot).air.Valid (Fin.append b a) ∧
        SuffixLinked b height rs := by
  rw [suffix_iff b height fits]
  constructor
  · intro ok
    exact ⟨honest height ok a,fun i _ => ok i⟩
  · rintro ⟨valid,tail⟩ i
    by_cases inside : i.val < Padding.base x h
    · rw [Padding.prefix_at rs height i.val inside,Option.getD_some]
      have pass : (Memory.data (Fin.append b a) i).slot = _ :=
        (valid_iff height _ _).mp valid i inside
      rw [Memory.data_append] at pass
      exact pass
    · exact tail i (le_of_not_gt inside)

end Uxn.ZK.Proof.Universal.AdjacentAir.BootSlots

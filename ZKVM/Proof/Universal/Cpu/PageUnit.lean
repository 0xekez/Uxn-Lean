import ZKVM.Proof.Universal.Cpu.PageData

/-! Combined CPU, phase and memory interface. The same theorem
applies on every aligned page, including padding before evaluation. -/
namespace Uxn.ZK.Proof.Universal.Cpu.PageUnit
open Cpu.Air AdjacentAir AdjacentAir.Slots Geometry
variable {c h : Nat}

def matrix (height : 4 ≤ h) (pages : Page h → Data) : Matrix c h width :=
  fun j a => witness (FieldAt c h) (pages (page height (Adjacent.index a))) (slotIndex a) j
where
  slotIndex (a : Geometry.Row h) := AdjacentAir.Slots.slot (Adjacent.index a)

theorem air_sound (height : 4 ≤ h) (m : Matrix c h width) (ok : (air c h).Valid m)
    (b : Page h) :
    ∃ x : Data, x.Valid ∧ x.accesses.length ≤ 13 ∧ x.retire.writes.length ≤ 1 ∧
      ∀ i, Matches x (read m (position b i)) i :=
  sound (FieldAt c h) _ ((air_iff height m).mp ok b)

theorem extract (height : 4 ≤ h) (m : Matrix c h width) (ok : (air c h).Valid m) :
    ∃ pages : Page h → Data, (∀ b, (pages b).Valid) ∧
      ∀ b i, Matches (pages b) (read m (position b i)) i := by
  choose pages good using air_sound height m ok
  exact ⟨pages,fun b => (good b).1,fun b => (good b).2.2.2⟩

end Uxn.ZK.Proof.Universal.Cpu.PageUnit

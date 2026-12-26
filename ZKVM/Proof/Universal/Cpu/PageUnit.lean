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

theorem matrix_read (height : 4 ≤ h) (pages : Page h → Data) (b : Page h) (i : Fin 16) :
    read (matrix (c := c) height pages) (position b i) = witness (FieldAt c h) (pages b) i := by
  funext j
  simp [AdjacentAir.read,matrix,matrix.slotIndex]

theorem matrix_matches (height : 4 ≤ h) (pages : Page h → Data) (b : Page h) (i : Fin 16) :
    Matches (pages b) (read (matrix (c := c) height pages) (position b i)) i := by
  rw [matrix_read]
  exact witness_matches _ _ _

theorem air_complete (height : 4 ≤ h) (pages : Page h → Data) (v : ∀ b, (pages b).Valid) :
    (air c h).Valid (matrix height pages) := by
  rw [air_iff height]
  intro b
  simp only [matrix_read]
  exact complete _ _ (v b)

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

theorem padded (height : 4 ≤ h) (pages : Page h → Option Data)
    (valid : ∀ b d, pages b = some d → d.Valid) :
    (air c h).Valid (matrix height (fun b => (pages b).getD Data.dummy)) := by
  apply air_complete
  intro b
  cases e : pages b with
  | none => exact Data.dummy_valid
  | some d => exact valid b d e

end Uxn.ZK.Proof.Universal.Cpu.PageUnit

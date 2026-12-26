import ZKVM.Proof.Universal.Cpu.Repeated
import ZKVM.Proof.Universal.Cpu.SlotRouter

namespace Uxn.ZK.Proof.Universal.Cpu.PageUnit
open Cpu.Air AdjacentAir AdjacentAir.Slots Geometry
variable {R : Type} {k c h l n : Nat}

abbrev width := 1861

def cpuCols : Lane (Fin width) 1750 := Fin.castAdd 111

def aux : Lane (Fin width) 34 :=
  Fin.natAdd 1750 ∘ Fin.natAdd 43 ∘ Fin.castAdd 34

def ctrl : SlotRouter.Signals (Fin width) :=
  SlotRouter.signals (Fin.natAdd 1750 ∘ Fin.castAdd 68)

def slot : Slot (Fin width) := Slot.layout (Fin.natAdd 1750 ∘ Fin.natAdd 43 ∘ Fin.natAdd 34)

def row : Cpu.Row (Fin width) := Repeated.row.map cpuCols

def layout : Cpu.Layout R width
    (Lane R 1750 × SlotRouter.Signals R × Lane R 34 × Slot R) :=
  Cpu.Layout.pair (Cpu.Layout.word 1750) (Cpu.Layout.pair SlotRouter.signals
    (Cpu.Layout.pair (Cpu.Layout.word 34) Slot.layout))

theorem read_cpu (u : Lane R width) : u ∘ cpuCols = (layout u).1 := rfl
theorem read_ctrl (u : Lane R width) : ctrl.map u = (layout u).2.1 := rfl
theorem read_aux (u : Lane R width) : u ∘ aux = (layout u).2.2.1 := rfl
theorem read_slot (u : Lane R width) : slot.map u = (layout u).2.2.2 := rfl
theorem read_row (u : Lane R width) : row.map u = Repeated.row.map (u ∘ cpuCols) := rfl

/-- Combining kernels retains the page guard and the translated-edge
schedule. Their physical input columns may overlap. -/
def join (a : Kernel c h k l) (b : Kernel c h k n) : Kernel c h k (l+n) where
  step := a.step.append b.step
  entry := a.entry.append b.entry
  exit := a.exit.append b.exit
  input := a.input.append b.input
  output := a.output.append b.output

theorem join_valid (a : Kernel c h k l) (b : Kernel c h k n)
    (height : 4 ≤ h) (m : Matrix c h k) :
    (join a b).air.Valid m ↔ a.air.Valid m ∧ b.air.Valid m := by
  simp only [Kernel.valid_iff _ _ height,Kernel.Accept,join,Block.append,Port.append,
    vanish_append,Product.append_eq,forall_and]
  constructor
  · rintro ⟨⟨x,y⟩,⟨u,v⟩,⟨p,q⟩,s,t⟩
    exact ⟨⟨x,u,p,s⟩,y,v,q,t⟩
  · rintro ⟨⟨x,u,p,s⟩,y,v,q,t⟩
    exact ⟨⟨x,y⟩,⟨u,v⟩,⟨p,q⟩,s,t⟩

def kernel (c h : Nat) : Kernel c h width 1744 :=
  join (Repeated.kernelAt cpuCols c h) (SlotRouter.kernel row.slots ctrl aux slot c h)

def air (c h : Nat) := (kernel c h).air

theorem count (c h : Nat) : (air c h).count = 2224 :=
  max_eq_left (show 1744 ≤ 2224 by decide)

def Valid [CommRing R] (u : Fin 16 → Lane R width) : Prop :=
  Repeated.Valid (fun i => u i ∘ cpuCols) ∧
  SlotRouter.Valid (fun i j => (row.slots j).map (u i)) (fun i => ctrl.map (u i))
    (fun i => u i ∘ aux) (fun i => slot.map (u i))

theorem air_iff (height : 4 ≤ h) (m : Matrix c h width) :
    (air c h).Valid m ↔ ∀ b : Page h, Valid (fun i => read m (position b i)) := by
  rw [air,kernel,join_valid _ _ height,Repeated.air_iffAt _ height,
    SlotRouter.air_iff _ _ _ _ height]
  simp only [Valid,forall_and]

end Uxn.ZK.Proof.Universal.Cpu.PageUnit

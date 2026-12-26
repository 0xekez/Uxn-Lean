import ZKVM.Proof.Universal.AdjacentAir.Peripherals.Core

/-! Embed independently verified layouts in a matrix by a fixed
selection of wires. A selection may share any number of physical cells. -/
namespace Uxn.ZK.Proof.Universal.AdjacentAir
open Geometry Cpu.Air
variable {K : Type} [Field K] {c h a d k l m n : Nat}

def Block.rewire (b : Block K k d a) (w : Fin k → Fin n) : Block K n d a where
  run x r := b.run x (r ∘ w)
  count := b.count
  bounded _ _ := b.bounded _ _
  degree p low := b.degree (p ∘ w) (fun _ => low _)

def Port.rewire (p : Port K k l) (w : Fin k → Fin n) : Port K n l where
  run r := p.run (r ∘ w)
  degree _ r low := p.degree _ (r ∘ w) (fun _ => low _)

def Layout.rewire (v : Layout c h k l) (w : Fin k → Fin n) : Layout c h n l :=
  ⟨v.body.rewire w,v.entry.rewire w,v.exit.rewire w,v.input.rewire w,v.output.rewire w⟩

theorem Layout.rewire_valid (v : Layout c h k l) (w : Fin k → Fin n) (t : Matrix c h n) :
    (v.rewire w).air.Valid t ↔ v.air.Valid (t ∘ w) := by
  rw [Layout.valid_iff,Layout.valid_iff]
  rfl

theorem Layout.rewire_count (v : Layout c h k l) (w : Fin k → Fin n) :
    (v.rewire w).count = v.count := rfl

theorem Layout.combine_count (v : Layout c h k l) (u : Layout c h k m) :
    (v.combine u).count ≤ v.count + u.count := by
  change max (v.body.count+u.body.count+(v.entry.count+u.entry.count)+
    (v.exit.count+u.exit.count)) (l+m) ≤ _
  unfold Layout.count
  omega

namespace Peripherals

def coreWire (h k : Nat) : Fin k → Fin (width h k) := Fin.castAdd (Memory.width h+1)
def memWire (h k : Nat) : Fin (Memory.width h) → Fin (width h k) :=
  Fin.natAdd k ∘ Fin.castAdd 1
def argWire (h k : Nat) : Fin 1 → Fin (width h k) :=
  Fin.natAdd k ∘ Fin.natAdd (Memory.width h)

def memAux : Fin 4 → Fin 8 := Fin.castAdd 4
def argAux : Fin 2 → Fin 8 := Fin.natAdd 4 ∘ Fin.castAdd 2
def writeAux : Fin 2 → Fin 8 := Fin.natAdd 4 ∘ Fin.natAdd 2

def extend (u : Fin m → Fin k) (w : Fin n → Fin l) : Fin (m+n) → Fin (k+l) :=
  Fin.append (Fin.castAdd l ∘ u) (Fin.natAdd k ∘ w)

theorem append_extend (b : Matrix c h k) (z : Matrix c h l)
    (u : Fin m → Fin k) (w : Fin n → Fin l) :
    Fin.append b z ∘ extend u w = Fin.append (b ∘ u) (z ∘ w) := by
  funext j
  cases j using Fin.addCases <;> simp [extend]

theorem append_pre (b : Matrix c h k) (z : Matrix c h l) (u : Fin m → Fin k) :
    Fin.append b z ∘ (Fin.castAdd l ∘ u) = b ∘ u := by
  funext j
  simp

def combineBase (u : Matrix c h k) (m : Memory.Before c h)
    (a : ArgumentSlots.Before c h) : Before c h k := Fin.append u (Fin.append m a)

def combineAux (m : Memory.After c h) (a : ArgumentSlots.After c h)
    (w : Matrix c h 2) : After c h := Fin.append m (Fin.append a w)

section
variable (u : Matrix c h k) (m : Memory.Before c h) (a : ArgumentSlots.Before c h)

@[simp] theorem core_base : combineBase u m a ∘ coreWire h k = u := by
  funext j
  exact Fin.append_left ..

@[simp] theorem mem_base : combineBase u m a ∘ memWire h k = m := by
  funext j
  exact (Fin.append_right u (Fin.append m a) (j.castAdd 1)).trans (Fin.append_left m a j)

@[simp] theorem arg_base : combineBase u m a ∘ argWire h k = a := by
  funext j
  exact (Fin.append_right u (Fin.append m a) (j.natAdd (Memory.width h))).trans (Fin.append_right m a j)

end

section
variable (m : Memory.After c h) (a : ArgumentSlots.After c h) (w : Matrix c h 2)

@[simp] theorem mem_aux : combineAux m a w ∘ memAux = m := by
  funext j
  exact Fin.append_left ..

@[simp] theorem arg_aux : combineAux m a w ∘ argAux = a := by
  funext j
  exact (Fin.append_right m (Fin.append a w) (j.castAdd 2)).trans (Fin.append_left a w j)

@[simp] theorem write_aux : combineAux m a w ∘ writeAux = w := by
  funext j
  exact (Fin.append_right m (Fin.append a w) (j.natAdd 2)).trans (Fin.append_right a w j)

end
end Peripherals
end Uxn.ZK.Proof.Universal.AdjacentAir

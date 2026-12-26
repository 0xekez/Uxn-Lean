import ZKVM.Proof.Universal.ControllerPadding

namespace Uxn.ZK.Proof.Universal.Controller.Compact
open Cpu.PageUnit Compute AdjacentAir Geometry Compiler
open Uxn.ZK.Proof.Stream
variable {I : Type} {u : Env I} {e : Uxn.ZK.Proof.Stream.Source I} {c h : I → Nat}
    {x : I → PublicInput} {y : I → PublicOutput} {ts : I → List Sample}

private theorem dummy (x : I → PublicInput) :
    Computes u (fun i => pageWord (x i) none) := by
  refine (Computes.const u []).fixed 0 (fun _ => le_rfl) ?_
  intro i j _
  rfl

def pairs (x : PublicInput) (ts : List Sample) (h : Nat) (a : Geometry.Row h) :=
  pagePair x ts (Adjacent.index a)

private theorem pair_width (x : PublicInput) (ts : List Sample) (h : Nat) (a : Geometry.Row h) :
    (pairs x ts h a).length = 1576 := by
  simp only [pairs,pagePair,pair_length,record_width]

variable (grid : Producer.Grid e u c h)
    (log : Count u (fun i => (x i).logSteps))
    (height : ∀ i, bootClockBits (x i) ≤ h i)
    (path : ∀ i, Console.Path (x i).args (x i).steps (Console.initial (x i)) false (ts i) (y i))
    (data : Captured e x ts)
include grid log height path data

theorem expanded : Batch.Table e (fun i => pairs (x i) (ts i) (h i)) := by
  have pages := grid.privateRows.mono (g := fun i => 2^(h i-4))
    (fun _ => Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))
  have pad := Batch.Table.pad grid.params (grid.height.sub (Count.const u 4)) pages (dummy x)
    (padded_data grid log height path data) (fun i => padded_size (height i) (path i))
    ⟨_,Poly.const 1576,fun i w hw => (padded_width w hw).le⟩
  refine Batch.Table.segments grid.params (grid.params.counter grid.height)
    ⟨_,Poly.const 1576,fun _ _ => (pair_width ..).le⟩
    (fun i => merge (tall (height i))) ?_ ?_
  · intro s
    exact pad.eq fun i a => suffixPair (height i) a s
  · intro s J a g t _ addr _
    exact ((Computes.const a (List.ofFn s)).append addr).congr fun _ => (merge_bits ..).symm

open private same_slot from ZKVM.Proof.Universal.Cpu.PageMachine in
theorem streamed : Streamed e h x ts := by
  refine Batch.Table.map (expanded grid log height path data) grid.params ?_
  intro J a g t access addr words
  have last : Bit a (fun i => decide ((Slots.slot (Adjacent.index (t i))).val = 15)) := by
    refine (addr.take (Count.const _ 4)).fixed 4 (fun _ => List.length_take_le ..) ?_
    intro i j eq
    dsimp only
    rw [same_slot (tall (height _)) (t i) (tall (height _)) (t j) eq]
  refine (last.ite words.second words.first).congr fun i => ?_
  simp only [item,enabled,decide_eq_true_eq]
  split <;> rename_i h <;> simp [h]

theorem complete :
    Producer.Peripherals.Input e u
      (fun i => Controller.Grid.core (c i) (h i) (x i) (y i))
      (fun i => source (c i) (h i) (x i) (ts i)) :=
  input grid log height path (streamed grid log height path data)

end Uxn.ZK.Proof.Universal.Controller.Compact

import ZKVM.Proof.Universal.ControllerCursor

/-! A single indexed stream of fixed-width records produces every
column of the processor table. CPU expansion is row-local. A second
projection of the same stream restores the two running cursors. -/
namespace Uxn.ZK.Proof.Universal.Controller.Compact
open Cpu.Air Cpu.PageUnit Compute Arithmetic AdjacentAir Geometry
open Uxn.ZK.Proof.Stream

variable {I : Type} {u : Env I} {e : Uxn.ZK.Proof.Stream.Source I} {c h : I → Nat}
    {x : I → PublicInput} {y : I → PublicOutput} {ts : I → List Sample}

def Streamed (e : Uxn.ZK.Proof.Stream.Source I) (h : I → Nat)
    (x : I → PublicInput) (ts : I → List Sample) :=
  Batch.Table e (fun i => item (x i) (ts i) (h i))

variable (grid : Producer.Grid e u c h)
    (log : Count u (fun i => (x i).logSteps))
    (height : ∀ i, bootClockBits (x i) ≤ h i)
    (path : ∀ i, Console.Path (x i).args (x i).steps (Console.initial (x i)) false (ts i) (y i))
    (data : Streamed e h x ts)
include grid height path data

theorem processor :
    Batch.Matrix e (Producer.F c h) (fun i =>
      processorRows (c i) (h i) (x i) (fun t => (Film (x i) (ts i))[t]?)) := by
  let p := fun i (b : Slots.Page (h i)) =>
    device (frameAt (x i) (ts i) (h i) (Slots.position b 0).val)
  let high := fun i => tall (height i)
  have hit (i) (j : Fin (2^h i)) :
      p i (Slots.page (high i) j) = device (frameAt (x i) (ts i) (h i) j.val) := by
    have a := same_page (height i) (Slots.page (high i) j) (Slots.slot j)
    rw [Slots.position_slot] at a
    exact congrArg (fun k => device (Film (x i) (ts i))[k]?) a.symm
  have keys : RepeatedKeys e high p := by
    refine Batch.Table.map data grid.params ?_
    intro J z g a access addr input
    have cards : Cards z (x ∘ g)
        (fun i => frameAt (x (g i)) (ts (g i)) (h (g i)) (Adjacent.index (a i)).val)
        (fun i => enabled (x (g i)) (Adjacent.index (a i))) := input
    exact cards.cpu.congr fun i => congrArg key (hit _ _).symm
  refine (matrix_of_repeated grid high p (fun i _ => Film.valid (path i) _) keys).eq ?_
  intro i
  funext j a
  simp only [Cpu.PageUnit.matrix,processorRows,hit]
  rfl

include log

theorem controller :
    Batch.Matrix e (Producer.F c h) (fun i =>
      hostRows (c i) (h i) (x i) (fun t => (Film (x i) (ts i))[t]?)) := by
  refine Producer.Peripherals.pass grid.params data
    (fun i => state (x i) (ts i) (h i)) ?_ ?_ ?_ ?_
  · have z := grid.params.get (Digits.zero log)
    exact (z.pair z).congr fun i => (state_zero (path i) _).symm
  · exact ⟨_,((Poly.const 3).mul (grid.params.size log.bound)).add (Poly.const 1),
      fun _ _ _ => (state_width ..).le⟩
  · have w := (Count.const u 298).add ((Count.const _ 6).mul log)
    refine ⟨_,grid.params.size (w.mul grid.ready.width).bound,?_⟩
    intro i a
    rw [Batch.row_length]
    exact Nat.mul_le_mul_right _ (HostCols.size _).le
  · intro J z g j access prev addr input
    let t := fun i => frameAt (x (g i)) (ts (g i)) (h (g i)) (j i).val
    let mark := fun i => enabled (x (g i)) (j i)
    have cards : Cards z (x ∘ g) t mark := by
      simpa only [Cards,item,Adjacent.index_row,Function.comp_apply,t,mark] using input
    have idx : Digits z (fun i => (x (g i)).logSteps) (fun i => (pointer (before (t i))).1) :=
      prev.first
    have off : Digits z (fun i => (x (g i)).logSteps) (fun i => (pointer (before (t i))).2) :=
      prev.second
    constructor
    · refine (compose (c := c ∘ g) (h := h ∘ g) (x := x ∘ g) (t := t) (en := mark)
        (grid.ready.pull access) cards idx off).congr fun i => ?_
      simp only [hostRows,Controller.Grid.pack,Adjacent.index_row]
      rfl
    · exact ((moves (cards.arm.map indices) idx).pair (moves (cards.arm.map offsets) off)).congr
        fun i => (state_next (height (g i)) (path (g i)) (j i)).symm

omit grid log height path data in
private theorem join {m n : I → Nat} {a : (i : I) → Matrix (c i) (h i) (m i)}
    {b : (i : I) → Matrix (c i) (h i) (n i)}
    (p : Batch.Matrix e (Producer.F c h) a) (q : Batch.Matrix e (Producer.F c h) b) :
    Batch.Matrix e (Producer.F c h) (fun i => Controller.Grid.matrix (a i) (b i)) :=
  Batch.Matrix.append p q

theorem input :
    Producer.Peripherals.Input e u
      (fun i => Controller.Grid.core (c i) (h i) (x i) (y i))
      (fun i => source (c i) (h i) (x i) (ts i)) :=
  by
  constructor
  · have full := join (c := c) (h := h) (m := fun _ => Cpu.PageUnit.width)
      (n := fun i => HostCols.width (x i).logSteps) (processor grid height path data)
      (controller grid log height path data)
    simp only [source,sourceAt,rows]
    exact full
  · exact Controller.Grid.ports grid.ready.width log

end Uxn.ZK.Proof.Universal.Controller.Compact

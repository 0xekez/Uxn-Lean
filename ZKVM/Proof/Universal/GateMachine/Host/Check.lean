import ZKVM.Proof.Universal.GateMachine.Host.Destination
import ZKVM.Proof.Universal.GateMachine.Host.Requirements
import ZKVM.Proof.Universal.GateMachine.Host.Fields
import ZKVM.Proof.Universal.GateMachine.Controller

/-! Evaluate the 17 disjuncts of the host relation at a single
opening, using the same access to the opened columns for every arm. -/
namespace Uxn.ZK.Proof.Universal.GateMachine.Host
open Compute Arithmetic Proximity Controller Geometry
open Uxn.ZK.Proof.Domain (Known)

variable {I : Type} {u : Env I} {f : I → Binary} {d : I → Nat}

private theorem concatenate {A : Type} (xs : List A) (g : (i : I) → A → List (f i).K)
    (each : ∀ j, Known u f (fun i => g i j)) :
    Known u f (fun i => xs.flatMap (g i)) := by
  induction xs with
  | nil => exact Known.none _ _
  | cons x xs ih => exact (each x).append ih

theorem guard {v : (i : I) → HostCols (f i).K (d i)}
    {x : (i : I) → Cpu.Row (f i).K} {s : (i : I) → Cpu.SlotRouter.Signals (f i).K}
    {e : I → UInt32} {empty : I → Bool}
    (r : Ready u f) (w : Fields u f v) (cpu : CpuData u f x) (dev : SignalsData u f s)
    (flag : Bit u empty) (exit : Fixed u e) :
    Known u f (fun i => Guard.test (v i).weights
      ((v i).alternatives (x i) (s i) (empty i) (e i))) := by
  have total : Value u f (fun i => ∑ j, (v i).weights j) := by
    refine Value.sum r.width (.const _ 17) _ ?_
    intro J z g k a idx
    exact (w.weights.pull a).lookup (r.width.pull a) k idx
  have facts := w.facts r cpu dev
  refine Known.append (Known.singleton (total.sub r.one))
    (concatenate (List.finRange 17) (fun i j =>
      ((v i).alternatives (x i) (s i) (empty i) (e i) j).map ((v i).weights j * ·)) ?_)
  intro j
  have dest := destination r facts flag (arms.get j)
  have gate := requirements r facts exit (arms.get j)
  exact (gate.append (w.out.check dest r.width)).scale r (atIdx r.width w.weights j)

private theorem row_map {R S T : Type} (p : Cpu.Row R) (f : R → S) (g : S → T) :
    (p.map f).map g = p.map (g ∘ f) := rfl

private theorem signals_map {R S T : Type} (p : Cpu.SlotRouter.Signals R) (f : R → S) (g : S → T) :
    (p.map f).map g = p.map (g ∘ f) := rfl

private theorem body_eq {K : Type} [Field K] {k d n : Nat}
    (w : HostCols (Fin k) d) (a : Cpu.Row (Fin k)) (b : Cpu.SlotRouter.Signals (Fin k))
    (empty : Bool) (exit : UInt32) (t : K) (r : Fin k → K) :
    (w.block a b empty exit n).run t r =
    (w.map r).checks (a.map r) (b.map r) ++ Guard.test (w.map r).weights
      ((w.map r).alternatives (a.map r) (b.map r) empty exit) := by
  simp only [HostCols.block,AdjacentAir.Block.append,HostCols.arithmetic,Guard.block,
    Guard.run,HostCols.map_forms]
  rfl

variable {c h n : I → Nat} {x : I → PublicInput} {y : I → PublicOutput}
    {j : (i : I) → Fin (h i+1)} {t : (i : I) → Scalar (c i) (h i)}

theorem checks (p : Site u c h j t) (ctx : Statement u n x y)
    (r : Rows c h (fun i => Controller.Grid.width (x i))) (data : Read u c h r) :
    Known u (Producer.F c h) (fun i =>
      (Controller.Grid.checks (c i) (h i) (x i) (y i)).run (t i) (r i)) := by
  have size := p.ready.width
  have cpuData := Vec.left data size (.const _ Cpu.PageUnit.width)
  have hostData := Vec.right data size (.const _ Cpu.PageUnit.width)
  have C := cpu size cpuData Cpu.PageUnit.row
  have D := signals size cpuData Cpu.PageUnit.ctrl
  have w := fields size ctx.log hostData
  have exit := Fixed.get (x := fun i => (y i).exitCode) Register.status ctx.status
  have body := w.arithmetic p.ready C D
  have arms := guard p.ready w C D ctx.empty exit
  refine (body.append arms).eq ?_
  intro i
  simp only [Controller.Grid.checks,body_eq,Controller.Grid.wires,HostCols.map_layout,
    row_map,signals_map,Controller.Grid.first]

end Uxn.ZK.Proof.Universal.GateMachine.Host

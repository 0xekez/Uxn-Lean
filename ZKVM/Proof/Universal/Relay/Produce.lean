import ZKVM.Proof.Universal.Relay.Machine
import ZKVM.Proof.Universal.GateMachine.Physical
import ZKVM.Proof.Universal.Producer.Peripherals

/-! The summaries are computed row by row on the committed base
matrix. No access to the prover's original stdin is needed here. -/
namespace Uxn.ZK.Proof.Universal
open Compute GateMachine Arithmetic Geometry AdjacentAir
open Uxn.ZK.Proof.Domain (Known)

def Processor.Routed (p : Processor) := ∀ {I : Type} {u : Env I} {n c : I → Nat}
    {x : I → PublicInput} {y : I → PublicOutput},
    let h := fun i => Limits.depth (n i) (x i)
    ∀ {j : (i : I) → Fin (h i+1)} {t : (i : I) → Scalar (c i) (h i)},
    Site u c h j t → Count u (fun i => (x i).logSteps) →
    ReadPair u (fun i => (p.routing (n i) (c i) (x i) (y i)).page) ∧
    ReadPair u (fun i => (p.routing (n i) (c i) (x i) (y i)).host)

namespace Relay
open Peripherals (width coreWire)
variable {I : Type} {u : Env I} {c h k l m n : I → Nat} {x : I → PublicInput}
  {v : (i : I) → Peripherals.Core (c i) (h i) (k i) (x i)}
  {p : (i : I) → Routing (v i) (m i) (n i)}
  {z : (i : I) → Scalar (c i) (h i)}

private theorem sums {p : (i : I) → Pair (c i) (h i) (k i) (l i)}
    (r : Rows c h k) (data : Read u c h r)
    (f : Ready u (Producer.F c h)) (a : Value u (Producer.F c h) z) (ports : ReadPair u p) :
    Known u (Producer.F c h) (fun i =>
      [sumAt (p i).input (z i) (r i),sumAt (p i).output (z i) (r i)]) :=
  (Known.singleton ((ports.1 r data).horner f a)).append
    (Known.singleton ((ports.2 r data).horner f a))

private theorem summary_eq {c h k l : Nat} (p : Port (Scalar c h) k l)
    (z : Scalar c h) (b : AdjacentAir.Matrix c h k) :
    summary p z b = (fun i => sumAt p z (line b i)) :=
  funext fun _ => Evaluation.correct _ _

theorem rowPins (site : Site u c h (fun _ => 0) (fun _ => 0))
    (cols : Count u k) (alpha : Value u (Producer.F c h) z)
    (cpu : ReadPair u (fun i => (p i).page)) (host : ReadPair u (fun i => (p i).host))
    (b : (i : I) → AdjacentAir.Matrix (c i) (h i) (width (h i) (k i)))
    (addr : (i : I) → Row (h i)) (data : Read u c h (fun i => line (b i) (addr i))) :
    Computes u (fun i => Batch.row (FieldAt (c i) (h i))
      (fun j => pins (p i) (z i) (b i) j (addr i))) := by
  have base := Vec.left data site.ready.width cols
  have page := sums _ base site.ready alpha cpu
  have ctrl := sums _ base site.ready alpha host
  have memory := sums _ data site.ready alpha (memPair site cols)
  refine ((page.append (ctrl.append memory)).data.congr fun i => ?_)
  rw [Batch.row_eq]
  apply congrArg
  simp only [List.ofFn_succ,List.ofFn_zero,pins,summary_eq]
  rfl

end Relay

open Uxn.ZK.Proof.Stream

theorem Processor.Routed.extend {p : Processor} (route : p.Routed) {I : Type}
    {n c : I → Nat} {x : I → PublicInput} {y : I → PublicOutput} {e : Source I} {u : Env I}
    (grid : Producer.Grid e u c (fun i => Limits.depth (n i) (x i)))
    (cols : Count u (fun i => p.columns (n i) (x i) (y i)))
    (log : Count u (fun i => (x i).logSteps))
    {t : Producer.Witness c (fun i => Limits.depth (n i) (x i))
      (fun i => p.width (n i) (x i) (y i)) (fun _ => 8)}
    (run : Producer.Assignment e u t) :
    Producer.Assignment e u (fun i =>
      Relay.extend (p.routing (n i) (c i) (x i) (y i)) (t i)) := by
  refine ⟨run.before,?_⟩
  intro J b w g a link sub acc alpha
  refine Batch.Matrix.append (n := fun _ => 6)
    (w := fun i => Relay.pins (p.routing (n (g i)) (c (g i)) (x (g i)) (y (g i))) (a i)
      (t (g i)).before)
    (run.after g a link sub acc alpha) ?_
  refine Batch.Table.map (run.before.pull link) sub ?_
  intro L f q addr r _ data
  have access := acc.trans r
  let h := fun i => Limits.depth (n (g (q i))) (x (g (q i)))
  have site : Site f (c ∘ g ∘ q) h (fun _ => 0) (fun _ => 0) :=
    ⟨grid.capacity.pull access,grid.height.pull access,.const _ 0,grid.ready.zero.pull access⟩
  obtain ⟨cpu,host⟩ := route (n := n ∘ g ∘ q) (x := x ∘ g ∘ q) (y := y ∘ g ∘ q)
    site (log.pull access)
  exact Relay.rowPins (p := fun i => p.routing (n (g (q i))) (c (g (q i)))
    (x (g (q i))) (y (g (q i)))) site (cols.pull access) (alpha.pull r) cpu host
    (fun i => (t (g (q i))).before) addr
    (Batch.known (widthCount site.height (cols.pull access)) data)

end Uxn.ZK.Proof.Universal

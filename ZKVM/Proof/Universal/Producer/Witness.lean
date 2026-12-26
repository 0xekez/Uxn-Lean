import ZKVM.Proof.Universal.Relay.Produce
import ZKVM.Proof.Universal.Producer.Family

/-! Application of the peripheral compiler to actual prover inputs.
A production index contains a Run and hence a valid ROM and a finite
successful execution. The machine reads only its encoded inputs. -/
namespace Uxn.ZK.Proof.Universal
open Compute Uxn.ZK.Proof.Stream Sources

theorem Producer.Assignment.params {I : Type} {e : Source I} {u w : Env I} {c h k l : I → Nat}
    {v : Producer.Witness c h k l} (p : Producer.Assignment e w v)
    (sub : Params e w) : Producer.Assignment e u v where
  before := p.before
  after := by
    intro J b z g a link q _ alpha
    have pulled := sub.pull link
    let bits := fun i => Compiler.pair (z.data i) (w.data (g i))
    have size : Poly b.scale (fun i => (bits i).length) := by
      simp only [bits,Compiler.pair_length]
      exact (((Poly.const 2).mul (q.size z.small)).add (Poly.const 1)).add
        (pulled.size (w.map g).small)
    let s : Env J := ⟨_,bits,size⟩
    have raw : Computes s (fun i => Compiler.pair (z.data i) (w.data (g i))) := Computes.data s
    have source : Params b s := ⟨q.data.pair pulled.data,Poly.base⟩
    have access : Compute.Access w s g := ⟨raw.second,pulled.scale⟩
    have more : Compute.Access z s id := ⟨raw.first,q.scale⟩
    exact p.after g a link source access (alpha.pull more)

namespace Processor

abbrev gridHeight (i : Production) := Limits.depth i.1 (inputs i)
abbrev gridCapacity (p : Processor) (i : Production) := p.cap i.1 (inputs i) (outputs i)
abbrev samples (i : Production) := (execution.trace (inputs i) i.2.stdin).rows

def SourceStream (p : Processor) := ∀ {u : Env Production},
  Producer.Grid Sources.prove u p.gridCapacity gridHeight →
  Count u (fun i => (inputs i).logSteps) →
  Producer.Peripherals.Input Sources.prove u
    (fun i => p.build i.1 (p.gridCapacity i) (inputs i) (outputs i))
    (fun i => p.source i.1 (p.gridCapacity i) (inputs i) (outputs i) (samples i))

theorem witnessMachine (p : Processor) (stream : p.SourceStream) (route : p.Routed) : p.family.WitnessStream := by
  intro u dim
  have head := prove_header.1
  obtain ⟨w,sub,keys,log⟩ := dim.params.extend head.log.read (by simpa using head.log.poly)
  have grid : Producer.Grid Sources.prove w p.gridCapacity gridHeight :=
    ⟨sub,dim.capacity.pull keys,dim.height.pull keys,dim.rows⟩
  have cols : Count w (fun i => p.columns i.1 (inputs i) (outputs i)) := by
    have width := (Count.const w 179).add ((Count.const w 4).mul grid.height)
    refine ((dim.base.pull keys).sub width).congr fun i => ?_
    change unary (p.width i.1 (inputs i) (outputs i) - (179+4*gridHeight i)) = _
    rw [Processor.width,AdjacentAir.Peripherals.width_eq]
    simp [gridHeight,Nat.add_assoc]
  have rom (i : Production) : (inputs i).rom.size ≤ 0xff00 := (execution.honest i.2).1
  have path (i : Production) : Console.Path (inputs i).args (inputs i).steps
      (Console.initial (inputs i)) false (samples i) (outputs i) :=
    (Console.path_iff _).mpr (execution.honest i.2).2.1
  have fits (i : Production) : AdjacentAir.Padding.Fits (inputs i) (samples i) :=
    ⟨(execution.honest i.2).2.1.bounded,(path i).accesses⟩
  have run := Producer.Peripherals.assignment grid head cols (stream grid log) rom
    (fun i => Limits.schedule i.1 (rom i)) fits (fun i => Limits.cells i.1 (inputs i))
    (y := outputs) (fun i => p.honest _ _ _ _ _ (rom i) (path i))
  exact (route.extend (n := Prod.fst) (x := inputs) (y := outputs) grid cols log run).params sub

end Processor
end Uxn.ZK.Proof.Universal

import ZKVM.Proof.Universal.PublicData.Depth
import ZKVM.Proof.Universal.Processor
import ZKVM.Proof.Universal.Checker.Controller

/-! Build the public parameter counters once for the three machines.
Only the local processor widths depend on its implementation. -/
namespace Uxn.ZK.Proof.Universal
open Compute Sources Uxn.ZK.Proof.Stream

namespace PublicData

variable {I : Type} {u : Env I} {n h k d : I → Nat}

theorem need (sec : Count u n) (height : Count u h) (base : Count u k) (count : Count u d) :
    Count u (fun i => Parameters.need (n i) (h i) (k i) (d i)) := by
  have weights := (bits (base.add (height.succ.mul (.const u 2)))).add (height.add (.const u 5))
  exact ((Count.const u 3).mul sec).max
    (((Count.const u 33).add height).max (sec.add (weights.max (bits count))))

theorem slots {j : (i : I) → Fin (h i+1)} (height : Count u h)
    (idx : Count u (fun i => (j i).val)) :
    Computes u (fun i => List.ofFn (Adjacent.slots (h i) (j i))) := by
  refine ofFn height _ ?_
  intro J z g k t bit
  exact bit.lt (idx.pull t)

end PublicData

namespace Processor

def Counts (p : Processor) := ∀ {I : Type} {e : Source I} {n : I → Nat}
    {x : I → PublicInput} {y : I → PublicOutput},
    Header e n x → Stream.Produces e (fun i => Code.bits (y i)) →
    Counter e (fun i => p.columns (n i) (x i) (y i)) ∧
    Counter e (fun i => p.count (n i) (x i) (y i))

theorem shape {p : Processor} (counts : p.Counts) : p.family.Shape := by
  intro I e n x y head out
  obtain ⟨cols,gates⟩ := counts (y := y) head out
  obtain ⟨_,q,sec,log⟩ := head.params
  obtain ⟨_,r,a,num⟩ := q.more cols
  obtain ⟨_,t,b,count⟩ := r.more gates
  obtain ⟨u,v,c,h⟩ := t.more (PublicData.depth head)
  have g := a.trans (b.trans c)
  have base : Count u (fun i => p.width (n i) (x i) (y i)) := by
    simp only [width,AdjacentAir.Peripherals.width_eq]
    exact (((num.pull (b.trans c)).add (.const _ 179)).add ((Count.const _ 4).mul h))
  have units := ((count.pull c).add (.const _ 246)).add ((Count.const _ 3).mul h)
  have field := PublicData.need (sec.pull g) h (base.add (.const _ 14)) units
  have args := ((Count.const _ 2).mul (log.pull g)).add (.const _ 10)
  exact ⟨v.counter (PublicData.third (field.max args).succ), v.counter h, v.counter base,
    v.counter (.const _ 14), v.counter h.succ⟩

end Processor
end Uxn.ZK.Proof.Universal

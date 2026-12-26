import ZKVM.Proof.Universal.GateMachine.Vector

/-! Recover each timestamp coordinate by putting that bit at the head
of the basis, then apply the one-bit selector. -/
namespace Uxn.ZK.Proof.Universal.GateMachine
open Arithmetic Compute Proximity Geometry AdjacentAir
open Uxn.ZK.Proof.Domain (Known axis Space)
open private swap reorder from ZKVM.Proof.Universal.AdjacentAir.Clock
variable {I : Type} {u : Env I} {h c : I → Nat} {f : I → Binary}

private theorem rotated {s : (i : I) → Cube (f i) (h i)} (v : Space u f s) (w : Width u f)
    {a : (i : I) → Fin (h i)} (idx : Count u (fun i => (a i).val)) :
    Space u f (fun i => reorder (s i) (a i)) := by
  refine Known.ofFn w v.dim (fun i j => (reorder (s i) (a i)).point (axis j)) ?_
  intro J d g j keys pos
  refine (v.pull keys).point (w.pull keys) (x := fun i => axis (j i) ∘ swap (a (g i))) ?_
  refine Compute.ofFn (v.dim.pull keys) _ ?_
  intro K z k b acc cur
  have t := idx.pull (keys.trans acc)
  have x := (cur.eq t).select (.const _ 0) ((cur.eq (.const _ 0)).select t cur)
  refine ((pos.pull acc).eq x).congr ?_
  intro i
  simp only [Function.comp_apply,axis,swap,Equiv.swap_apply_def,Fin.ext_iff,decide_eq_true_eq]
  split_ifs <;> rfl

theorem Site.clock {j : (i : I) → Fin (h i+1)} {t : (i : I) → Scalar (c i) (h i)}
    (p : Site u c h j t) :
    Vec u (Producer.F c h) (fun i => Padding.clock (c i) (h i) (t i)) := by
  refine Known.ofFn p.ready.width p.height _ ?_
  intro J d g k b idx
  have z := p.pull b
  exact selector z.ready (rotated (a := k) z.space z.ready.width idx) z.outside
    (.const _ 1) (target := fun _ _ => true)
    (ofFn z.height _ (fun _ _ _ _ => Bit.const _ true)) z.point

end Uxn.ZK.Proof.Universal.GateMachine

import ZKVM.Proof.Universal.GateMachine.Project

/-! Public selectors used by both controller and processor gates. -/
namespace Uxn.ZK.Proof.Universal.GateMachine.Site
open Compute Arithmetic Geometry AdjacentAir
variable {I : Type} {u : Env I} {c h : I → Nat} {x : I → PublicInput}
    {j : (i : I) → Fin (h i+1)} {t : (i : I) → Scalar (c i) (h i)}
    (p : Site u c h j t)
include p

private theorem broadcast (b : Bool) :
    Computes u (fun i => List.ofFn fun _ : Fin (h i) => b) :=
  ofFn p.height _ (fun _ _ _ _ => Bit.const _ b)

theorem first : Value u (Producer.F c h) (fun i => Adjacent.first (c i) (h i) (t i)) :=
  selector p.ready p.space p.outside p.height (p.broadcast false) p.point

theorem last : Value u (Producer.F c h) (fun i => Adjacent.last (c i) (h i) (t i)) :=
  selector p.ready p.space p.outside p.height (p.broadcast true) p.point

theorem carry {a : (i : I) → Fin (h i)} (idx : Count u (fun i => (a i).val)) :
    Value u (Producer.F c h) (fun i => Adjacent.carry (c i) (a i) (t i)) :=
  selector p.ready p.space p.outside idx.succ
    (PublicData.slots (j := fun i => (a i).castSucc) p.height idx) p.point

theorem suffix (log : Count u (fun i => (x i).logSteps)) :
    Value u (Producer.F c h) (fun i => BootSlots.suffix (c i) (h i) (x i) (t i)) :=
  selector p.ready (GateMachine.reverse p.ready.width p.space) p.outside
    (p.height.sub (log.add (.const _ 4))) (p.broadcast true) p.point

theorem markAt {a : I → Fin 16} (idx : Count u (fun i => (a i).val)) :
    Value u (Producer.F c h) (fun i => Slots.mark (c i) (h i) (a i) (t i)) :=
  selector p.ready p.space p.outside (.const _ 4)
    (target := fun i k => (a i).val.testBit k.val) (PublicData.binary p.height idx) p.point

theorem mark (s : Fin 16) :
    Value u (Producer.F c h) (fun i => Slots.mark (c i) (h i) s (t i)) :=
  p.markAt (a := fun _ => s) (.const _ s.val)

theorem atIndex {m : I → Nat} (bits : Digits u h m) :
    Value u (Producer.F c h) (fun i => BootSlots.atIndex (c i) (h i) (m i) (t i)) :=
  selector p.ready p.space p.outside p.height
    (target := fun i k => (m i).testBit k.val) bits p.point

end Uxn.ZK.Proof.Universal.GateMachine.Site

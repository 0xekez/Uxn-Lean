import ZKVM.Proof.Universal.GateMachine.Host.Values

/-! The two cursor carries and four zero tests can be read uniformly,
even with a zero-width cursor. -/
namespace Uxn.ZK.Proof.Universal.GateMachine.Host
open Compute Arithmetic Proximity Controller Cpu.Air
open Uxn.ZK.Proof.Domain (Known)
variable {I : Type} {u : Env I} {f : I → Binary} {d : I → Nat}
    {x y : (i : I) → Fin (d i) → (f i).K}

theorem before {b : (i : I) → (f i).K}
    (init : Value u f b) (data : Vec u f x) :
    Vec u f (fun i => Scan.before (b i) (x i)) := by
  refine Known.ofFn init.width (Vec.size data) _ ?_
  intro J z g k a idx
  have v := (data.pull a).lookup (init.width.pull a)
    (fun i => ⟨(k i).val-1,by have := (k i).isLt; omega⟩) idx.pred
  refine (Value.select idx.zero (init.pull a) v).eq fun i => ?_
  simp only [Scan.before,beq_iff_eq]
  split <;> rfl

theorem one (r : Ready u f) (num : Count u d) :
    Vec u f (fun i => bits (f i).K (1 : BitVec (d i))) :=
  Producer.Peripherals.clockLane r (PublicData.binary num (.const _ 1))

theorem increment (r : Ready u f) (a : Vec u f x) (b : Vec u f y) :
    Vec u f (fun i => HostCols.increment (x i) (y i)) :=
  Vec.plus a (Vec.plus (one r (Vec.size a)) (before r.zero b) r.width) r.width

theorem add (r : Ready u f) (a : Vec u f x) (b : Vec u f y) :
    Known u f (fun i => Cpu.Air.Add.residuals (x i) (bits (f i).K (1 : BitVec (d i))) 0 (y i)) := by
  have step := one r (Vec.size a)
  have prev := before r.zero b
  refine Known.ofFn r.width (Vec.size a) _ ?_
  intro J z g k u' idx
  have t := r.pull u'
  have l := (a.pull u').lookup t.width k idx
  have h := (step.pull u').lookup t.width k idx
  have p := (prev.pull u').lookup t.width k idx
  have cur := (b.pull u').lookup t.width k idx
  exact cur.sub ((t.mul l h).add (t.mul (l.add h) p))

theorem zeroTest (r : Ready u f) (a : Vec u f x) (b : Vec u f y) :
    Known u f (fun i => ZeroTest.residuals (x i) (y i)) := by
  have prev := before r.one b
  refine Known.ofFn r.width (Vec.size a) _ ?_
  intro J z g k u' idx
  have t := r.pull u'
  have l := (a.pull u').lookup t.width k idx
  have p := (prev.pull u').lookup t.width k idx
  have cur := (b.pull u').lookup t.width k idx
  exact cur.sub (t.mul p (t.one.sub l))

end Uxn.ZK.Proof.Universal.GateMachine.Host

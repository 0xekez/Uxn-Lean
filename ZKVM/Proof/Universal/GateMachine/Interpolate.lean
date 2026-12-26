import ZKVM.Proof.Universal.GateMachine.Boot

/-! Sparse boot interpolation in a streaming pass. The state consists
of the low h index bits and 34 partial field sums. -/
namespace Uxn.ZK.Proof.Universal.GateMachine
open Compiler Compute Arithmetic Geometry AdjacentAir Uxn.ZK.Proof.Stream
open Uxn.ZK.Proof.Domain (Known symbols)
open Producer.Peripherals (accessRegister slotLane)
open private partialSum next from ZKVM.Proof.Arithmetic.Sum

private def partialBoot (c h : Nat) (xs : List Universal.Access) (t : Scalar c h) (m : Nat)
    (k : Fin 34) :=
  partialSum (fun j : Fin xs.length => BootSlots.atIndex c h j.val t *
    BootSlots.encode (Scalar c h) (some (xs.get j)) k) m

private theorem bootTotal (c h : Nat) (xs : List Universal.Access) (t : Scalar c h) :
    partialBoot c h xs t xs.length = BootSlots.interpolate c h xs.toArray t := by
  funext k
  simp only [partialBoot,partialSum,BootSlots.interpolate,BootSlots.weighted,
    BootSlots.weights,Vector.getElem_ofFn,List.getElem_toArray,
    List.get_eq_getElem]
  apply Finset.sum_congr rfl
  intro i _
  simp only [if_pos i.isLt]

variable {I : Type} {u : Env I} {e : Source I} {c h : I → Nat} {x : I → PublicInput}
    {j : (i : I) → Fin (h i+1)} {t : (i : I) → Scalar (c i) (h i)}

abbrev BootValues (c h : I → Nat) (x : I → PublicInput) (t : (i : I) → Scalar (c i) (h i)) :=
  fun i => List.ofFn (BootSlots.interpolate (c i) (h i) (boot (x i)).toArray (t i))

theorem interpolate (q : Params e u) (p : Site u c h j t)
    (data : Stream.Produces e (fun i => pack (boot (x i)) accessRegister.put)) :
    Stream.Produces e (fun i => symbols (Producer.F c h i) (BootValues c h x t i)) := by
  let xs := fun i => boot (x i)
  let f := Producer.F c h
  let acc := fun i m => partialBoot (c i) (h i) (xs i) (t i) m
  let state := fun i m => pair (digits (h i) m) (symbols (f i) (List.ofFn (acc i m)))
  have size : Small e.toClock (fun i => (xs i).length) state := by
    have len := q.size p.ready.width.bound
    refine ⟨_,((((Poly.const 2).mul (q.size p.height.bound)).add (.const 1)).add
      ((Poly.const 34).mul len)),?_⟩
    intro i m _
    simp only [state,pair_length,digits_length,Uxn.ZK.Proof.Domain.length,List.length_ofFn,f,le_refl]
  have start : Computes u (fun i => state i 0) := by
    have zero : Known u f (fun i => List.ofFn (acc i 0)) := by
      refine Known.ofFn p.ready.width (Count.const _ 34) _ ?_
      intro J a g k keys _
      exact (p.ready.pull keys).zero.eq fun i => by simp [acc,partialBoot,partialSum]
    exact (Digits.zero p.height).pair zero.data
  have narrow : Narrow e.toClock xs (fun _ => accessRegister.put) :=
    ⟨_,Poly.const accessRegister.width,fun _ _ _ => accessRegister.short _⟩
  have result : Stream.Produces e (fun i => state i (xs i).length) := by
    refine scan q data narrow state size start ?_
    intro J a g m keys prev row
    have point := p.pull keys
    have index : Digits a (h ∘ g) (fun i => (m i).val) := prev.first
    have weight := point.atIndex index
    have fields := slotLane (a := fun i => some ((xs (g i)).get (m i))) point.ready row
    have known : Known a (f ∘ g) (fun i => List.ofFn (acc (g i) (m i).val)) :=
      ⟨(Count.const _ 34).congr fun _ => by simp,prev.second⟩
    have sum : Known a (f ∘ g) (fun i => List.ofFn (acc (g i) ((m i).val+1))) := by
      refine Known.ofFn point.ready.width (Count.const _ 34) _ ?_
      intro L b v k u' idx
      have r := point.ready.pull u'
      have left := (known.pull u').lookup r.width k idx
      have right := (fields.pull u').lookup r.width k idx
      refine (left.add (r.mul (weight.pull u') right)).eq ?_
      intro i
      exact («next» (fun z : Fin (xs (g (v i))).length =>
        BootSlots.atIndex (c (g (v i))) (h (g (v i))) z.val (t (g (v i))) *
        BootSlots.encode (Scalar _ _) (some ((xs (g (v i))).get z)) (k i)) (m (v i))).symm
    exact index.succ.pair sum.data
  exact result.second.congr fun _ => by simp only [acc,bootTotal,BootValues,f,xs]

end Uxn.ZK.Proof.Universal.GateMachine

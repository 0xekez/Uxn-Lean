import ZKVM.Proof.Universal.GateMachine.Terms
import ZKVM.Proof.Universal.Producer.Peripherals.Writes

/-! Local lane projections and pointwise arithmetic. The widths of
the clock, address and cursor lanes need only unary counters. -/
namespace Uxn.ZK.Proof.Universal.GateMachine
open Compute Arithmetic Proximity Geometry
open Uxn.ZK.Proof.Domain (Known)
variable {I : Type} {u : Env I} {m n : I → Nat} {f : I → Binary}

abbrev Vec (u : Env I) (f : I → Binary) {m : I → Nat}
    (x : (i : I) → Fin (m i) → (f i).K) :=
  Known u f (fun i => List.ofFn (x i))

namespace Vec
variable {x y : (i : I) → Fin (m i) → (f i).K}
    {a : (i : I) → (f i).K}

theorem size (v : Vec u f x) : Count u m := v.count.congr (fun _ => by simp)

theorem pick (v : Vec u f x) (w : Width u f) (num : Count u n)
    (wire : (i : I) → Fin (n i) → Fin (m i)) {o : I → Nat} (start : Count u o)
    (addr : ∀ i j, (wire i j).val = o i+j.val) :
    Vec u f (fun i => x i ∘ wire i) := by
  refine Known.ofFn w num _ ?_
  intro J z g k access idx
  exact (v.pull access).lookup (w.pull access) (fun i => wire (g i) (k i))
    (((start.pull access).add idx).congr fun _ => congrArg unary (addr _ _).symm)

theorem left {r : (i : I) → Fin (m i+n i) → (f i).K} (v : Vec u f r) (w : Width u f)
    (count : Count u m) : Vec u f (fun i => r i ∘ Fin.castAdd (n i)) :=
  pick v w count _ (.const _ 0) (by simp)

theorem right {r : (i : I) → Fin (m i+n i) → (f i).K} (v : Vec u f r) (w : Width u f)
    (count : Count u m) : Vec u f (fun i => r i ∘ Fin.natAdd (m i)) :=
  pick v w (((size v).sub count).congr fun _ => by simp) _ count (by simp)

theorem singleton (v : Value u f a) : Vec u f (fun i (_ : Fin 1) => a i) :=
  (Known.singleton v).eq fun _ => by simp

theorem empty (u : Env I) (f : I → Binary) (r : (i : I) → Fin 0 → (f i).K) :
    Vec u f r := (Known.none u f).eq fun _ => by simp

theorem plus (v : Vec u f x) (w : Vec u f y) (sz : Width u f) :
    Vec u f (fun i j => x i j + y i j) := by
  refine Known.ofFn sz (size v) _ ?_
  intro J z g k b idx
  exact ((v.pull b).lookup (sz.pull b) k idx).add ((w.pull b).lookup (sz.pull b) k idx)

theorem minus (v : Vec u f x) (w : Vec u f y) (sz : Width u f) :
    Vec u f (fun i j => x i j - y i j) := by
  refine Known.ofFn sz (size v) _ ?_
  intro J z g k b idx
  exact ((v.pull b).lookup (sz.pull b) k idx).sub ((w.pull b).lookup (sz.pull b) k idx)

theorem times (v : Vec u f x) (r : Ready u f) (b : Value u f a) :
    Vec u f (fun i j => a i * x i j) :=
  (v.scale r b).eq fun _ => by simp [Function.comp_def]

theorem constant (num : Count u m) (v : Value u f a) : Vec u f (fun i (_ : Fin (m i)) => a i) :=
  Known.ofFn v.width num _ (fun _ _ k _ => v.pull k)

theorem checks (v : Vec u f x) (r : Ready u f) :
    Known u f (fun i => Cpu.Air.bitChecks (x i)) := by
  refine Known.ofFn r.width (size v) _ ?_
  intro J z g k b idx
  have ready := r.pull b
  have value := (v.pull b).lookup ready.width k idx
  exact ready.mul value (value.sub ready.one)

theorem dot (v : Vec u f x) (r : Ready u f) :
    Value u f (fun i => ∑ j, MemoryAir.basis (f i) (m i) j * x i j) := by
  refine Value.sum r.width (size v) _ ?_
  intro J z g k b idx
  have ready := r.pull b
  exact ready.mul (Producer.Peripherals.basis ready.width k idx)
    ((v.pull b).lookup ready.width k idx)

theorem comparison {z : (i : I) → Fin (m i+1) → (f i).K}
    (v : Vec u f x) (w : Vec u f y) (p : Vec u f z) (r : Ready u f) :
    Known u f (fun i => MemoryAir.Less.residuals (x i) (y i) (z i)) := by
  have lo := p.lookup r.width (fun _ => 0) (Count.const _ 0)
  refine Known.append (Known.singleton lo) (Known.ofFn r.width (size v) _ ?_)
  intro J b g k a idx
  have ready := r.pull a
  have l := (v.pull a).lookup ready.width k idx
  have h := (w.pull a).lookup ready.width k idx
  have prev := (p.pull a).lookup ready.width (fun i => (k i).castSucc) idx
  have cur := (p.pull a).lookup ready.width (fun i => (k i).succ) idx.succ
  exact cur.sub ((ready.mul (ready.one.sub l) h).add (ready.mul (ready.one.sub (l.add h)) prev))

end Vec
end Uxn.ZK.Proof.Universal.GateMachine

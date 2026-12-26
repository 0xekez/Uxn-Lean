import ZKVM.Proof.Universal.Producer.Peripherals.Scan

/-! The digest updates from the same ten wires checked by the AIR,
so it needs neither a stream of output events nor a second CPU run. -/
namespace Uxn.ZK.Proof.Universal.Producer.Peripherals
open Compute Uxn.ZK.Proof.Stream Geometry Arithmetic AdjacentAir Adjacent
open Uxn.ZK.Proof.Domain (Known)

variable {I : Type} {e : Uxn.ZK.Proof.Stream.Source I} {u : Env I} {c h k : I → Nat}
    {x : I → PublicInput} {v : Cores c h k x} {s : Sources c h k}

theorem basis {f : I → Proximity.Binary} {n : I → Nat}
    (width : Width u f) (j : (i : I) → Fin (n i)) (idx : Count u (fun i => (j i).val)) :
    Value u f (fun i => MemoryAir.basis (f i) (n i) (j i)) := by
  refine Value.bits width ?_
  intro J z g t access atT
  simp only [MemoryAir.basis,Equiv.symm_apply_apply]
  exact atT.eq (idx.pull access)

theorem advance {f : I → Proximity.Binary} {a p : (i : I) → (f i).K}
    {r : (i : I) → Fin 10 → (f i).K}
    (field : Ready u f) (z : Value u f a) (prev : Value u f p)
    (ports : Known u f (fun i => List.ofFn (r i))) :
    Value u f (fun i => Writes.advance (MemoryAir.basis (f i) 9) (a i) (r i) (p i)) := by
  have packed : Value u f (fun i => Writes.linear (MemoryAir.basis (f i) 9) (r i)) := by
    refine Value.sum field.width (Count.const _ 9) _ ?_
    intro J y g j access idx
    have small := field.width.pull access
    refine (field.pull access).mul (basis small j idx) ((ports.pull access).lookup small
      (fun i => Writes.lane (j i)) ?_)
    refine ((idx.lt (Count.const _ 8)).select (idx.add (Count.const _ 2)) (Count.const _ 1)).congr ?_
    intro i
    by_cases lo : (j i).val < 8 <;> simp [Writes.lane,lo]
  have act := (ports.lookup field.width (fun _ => 0) (Count.const _ 0)).add
    (ports.lookup field.width (fun _ => 1) (Count.const _ 1))
  exact prev.add (field.mul act (((field.mul z prev).add packed).sub prev))

theorem writes (d : Grid e u c h) (cols : Count u k) (inp : Input e u v s)
    (linked : ∀ i, Writes.Linked (v i).writes (s i).rows (s i).events)
    {a : (i : I) → Scalar (c i) (h i)} (z : Value u (F c h) a) :
    Batch.Matrix e (F c h) (fun i =>
      Writes.columns (Writes.witness (F c h i) (a i) (s i).events)) := by
  refine pairs d inp.rows _ (fun _ => Writes.first ..) ?_
  intro J y g j access prev _ data
  have port := inp.ports.writes g (fun i => read (s (g i)).rows (j i)) access
    (Batch.known (cols.pull access) data)
  refine (advance (d.ready.pull access) (z.pull access) prev port).eq ?_
  intro i
  exact ((linked (g i) (j i)).advance_eq _ _ _).trans (Writes.next _ _ _ _).symm

end Uxn.ZK.Proof.Universal.Producer.Peripherals

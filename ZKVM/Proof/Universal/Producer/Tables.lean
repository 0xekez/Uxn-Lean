import ZKVM.Proof.Universal.Producer.Material

/-! Stream a matrix on all sixteen public cosets. The four label
bits sit above the h row bits, including when h is zero. No positive
slack premise is needed for the shifted universal domain. -/
namespace Uxn.ZK.Proof.Universal.Producer
open Compute Uxn.ZK.Proof.Stream Geometry Proximity Arithmetic
open Uxn.ZK.Proof.Additive (Label label localIndex select board cache extendAll)
variable {I : Type} {e : Source I} {u : Env I} {c h k l s : I → Nat}

def combine (h : Nat) : Geometry.Row h × Label ≃ Point h :=
  Batch.glue (show h+1+(0+3) = Constraint.dim 0 (h+1)+4 by rfl)

@[simp] theorem combine_low {h : Nat} (x : Geometry.Row h) (y : Label) :
    localIndex (combine h (x,y)) = x := by
  funext j
  exact Batch.glue_left _ _ _ j _

@[simp] theorem combine_high {h : Nat} (x : Geometry.Row h) (y : Label) :
    select (combine h (x,y)) = y := by
  funext j
  have lt : Constraint.dim 0 (h+1)+j.val < h+1+(0+3) := by unfold Constraint.dim; omega
  rw [Additive.select,dif_pos lt]
  exact Batch.glue_right _ _ _ j lt

namespace Grid
variable (d : Grid e u c h)
include d

theorem fromCosets {v : (i : I) → DataAt (c i) (h i)}
    (tables : ∀ z : Label, Batch.Stored e (F c h)
      (fun i => v i (label (c i) 0 (h i+1) z))) :
    Batch.Column e (F c h) (fun i (x : Point (h i)) =>
      (v i (label (c i) 0 (h i+1) (select x))).get (localIndex x)) := by
  refine Batch.Table.segments d.params (d.params.counter d.dim)
    ⟨_,d.params.size d.ready.width.bound,fun _ _ => (Binary.write_length ..).le⟩
    (fun i => combine (h i)) ?_ ?_
  · intro z
    simp only [combine_low,combine_high]
    exact tables z
  · intro z J a g x _ addr _
    exact (addr.append (Computes.const a (List.ofFn z))).congr fun _ => (Batch.glue_bits ..).symm

variable {v : (i : I) → Fin (k i) → DataAt (c i) (h i)}
    {r : (i : I) → Fin (k i) → Cells (c i) (h i)}

theorem collect (num : Count u k) (tables : Cache e u c h v) :
    Batch.Matrix e (F c h) (fun i => board (cache (v i))) := by
  refine Batch.Matrix.collect d.params d.dim d.rows num d.ready.width ?_
  intro J a z g j link sub access idx
  have out := (d.pull link sub access).fromCosets (v := fun x => v (g x) (j x))
    (tables g j link sub access idx)
  refine out.eq fun x => ?_
  funext i
  rw [board,cache,Vector.getElem_ofFn,Additive.Table.get_build]
  rfl

theorem slice (num : Count u k) (tables : Cache e u c h v) (t : Label) :
    Batch.Matrix e (F c h) (fun i j => (v i j (label (c i) 0 (h i+1) t)).get) := by
  refine Batch.Matrix.collect d.params d.height d.privateRows num d.ready.width ?_
  intro J a z f j link sub keys idx
  exact tables f j link sub keys idx t

theorem extend {w : (i : I) → Circuit.PrivateRows (c i) (h i) (k i)}
    (trace : Batch.Matrix e (F c h) w) (mask : Bank e u c h r) :
    Cache e u c h (fun i => extendAll (fun j => Additive.Table.build (w i j)) (r i)) := by
  intro J a z f j link sub keys idx t
  have q := d.pull link sub keys
  have src := Batch.Stored.build ((trace.pull link).column sub q.ready.width j idx)
  exact src.extend (mask f j link sub keys idx) sub q.ready q.space q.outside
    q.ready.zero (q.offset t)

theorem prepare (num : Count u k) {w : (i : I) → Circuit.PrivateRows (c i) (h i) (k i)}
    (trace : Batch.Matrix e (F c h) w) (mask : Bank e u c h r) :
    Batch.Matrix e (F c h) (fun i => board (Geometry.prepare (w i) (r i))) :=
  d.collect num (d.extend trace mask)

theorem empty (num : Count u k) :
    Batch.Matrix e (F c h) (fun i (_ : Fin (k i)) (_ : Geometry.Row (h i)) => 0) := by
  refine Batch.Matrix.collect d.params d.height d.privateRows num d.ready.width ?_
  intro J a z f j link sub keys idx
  have q := d.pull link sub keys
  exact Batch.Table.generate sub (sub.counter q.height) q.privateRows
    (fun _ _ l _ => q.ready.zero.pull l)

theorem high (mask : Bank e u c h r) :
    Cache e u c h (fun i j => Hiding.short (r i j)) := by
  intro J a z f j link sub keys idx t
  have q := d.pull link sub keys
  exact (mask f j link sub keys idx).transfer sub q.ready q.space
    (q.offset (Additive.unit 0)) (q.offset t)

theorem blind {m : Randomness c h k l s} (data : Material e u c h k l s m) :
    Batch.Column e (F c h) (fun i => Circuit.blindWord (m i)) := by
  let v := fun i => Additive.extend (Constraint.subspace (c i) 0 (h i+1))
    (Constraint.outside (c i) 0 (h i+1)) 0 (m i).left (m i).right
  have col := d.fromCosets (v := v) (fun t => data.left.extend data.right d.params d.ready d.space
    d.outside d.ready.zero (d.offset t))
  exact col.eq fun i => by funext x; simp only [Circuit.blindWord,Geometry.expand,Additive.Table.get_build,v]

end Grid
end Uxn.ZK.Proof.Universal.Producer

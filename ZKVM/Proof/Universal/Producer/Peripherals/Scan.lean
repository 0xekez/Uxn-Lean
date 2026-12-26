import ZKVM.Proof.Universal.Producer.Peripherals.Input

/-! Long streams carry their own row addresses in little-endian
order. One forward pass both updates a short register and emits a
record under the same address. -/
namespace Uxn.ZK.Proof.Universal.Producer.Peripherals
open Compute Uxn.ZK.Proof.Stream Geometry Arithmetic AdjacentAir Adjacent

variable {I : Type} {e : Uxn.ZK.Proof.Stream.Source I} {u : Env I} {c h : I → Nat}
    {v w : (i : I) → Geometry.Row (h i) → Bits}

theorem pass (params : Params e u) (tab : Batch.Table e v) (s : I → Nat → Bits)
    (start : Stream.Produces e (fun i => s i 0)) (state : Small e.toClock (fun i => 2^h i) s)
    (small : Batch.Compact e.toClock w)
    (step : ∀ {J : Type} {a : Env J} (f : J → I) (j : (i : J) → Fin (2^h (f i))),
      Compute.Access u a f → Computes a (fun i => s (f i) (j i).val) →
      Computes a (fun i => List.ofFn (row _ (j i))) →
      Computes a (fun i => v (f i) (row _ (j i))) →
      Computes a (fun i => w (f i) (row _ (j i))) ∧
        Computes a (fun i => s (f i) ((j i).val+1))) :
    Batch.Table e w := by
  let src := fun i j => Batch.record (v i) (row _ j)
  let dst := fun i j => Compiler.frame (Batch.record (w i) (row _ j))
  have input : Stream.Produces e (fun i => records (List.ofFn (src i))) := by
    refine tab.data.congr fun i => ?_
    simp only [Batch.encode,Batch.order,Stream.pack,records,List.flatMap_def,List.map_ofFn]
    rfl
  have size : PerRow e.toClock (fun i => 2^h i) (fun i j => (src i j).length) := by
    obtain ⟨_,p,b⟩ := tab.small.narrow tab.dim (fun i => Batch.order (h i))
    exact (p.map Sigma.fst).mono fun _ => b _ _ (Batch.mem _)
  have go : Stream.Produces e (fun i => Compiler.pair (blocks (dst i)) (s i (2^h i))) := by
    refine Stream.Produces.pass params.data params.scale start input tab.rows state size ?_
    intro J a f j access prev data
    obtain ⟨out,next⟩ := step f j access prev data.first data.second
    exact (framed (data.first.pair out)).pair next
  refine ⟨tab.dim,small,go.first.congr fun _ => ?_⟩
  simp only [blocks,Batch.encode,Batch.order,Stream.pack,List.flatMap_def,List.map_ofFn]
  rfl

theorem pairs (d : Grid e u c h) (tab : Batch.Table e v)
    (w : (i : I) → Writes.Trace (Scalar (c i) (h i)) (h i))
    (start : ∀ i, (w i)[0] = 1)
    (step : ∀ {J : Type} {a : Env J} (f : J → I) (j : (i : J) → Fin (2^h (f i))),
      Compute.Access u a f → Value a (F (c ∘ f) (h ∘ f)) (fun i => (w (f i))[(j i).val]) →
      Computes a (fun i => List.ofFn (row _ (j i))) →
      Computes a (fun i => v (f i) (row _ (j i))) →
      Value a (F (c ∘ f) (h ∘ f)) (fun i => (w (f i))[(j i).val+1])) :
    Batch.Matrix e (F c h) (fun i => Writes.columns (w i)) := by
  let s := fun i (t : Nat) => (F c h i).write ((w i)[t]?.getD 0)
  refine pass d.params tab s ?_ ?_ ?_ ?_
  · refine (d.params.get d.ready.one).congr fun i => ?_
    simp [s,start]
  · exact ⟨_,d.params.size d.ready.width.bound,fun _ _ _ => (Proximity.Binary.write_length ..).le⟩
  · exact ⟨_,(Poly.const 2).mul (d.params.size d.ready.width.bound),fun _ _ => (Batch.row_length ..).le⟩
  · intro J a f j access prev addr data
    have old : Value a (F (c ∘ f) (h ∘ f)) (fun i => (w (f i))[(j i).val]) :=
      prev.congr fun i => by simp [s,F]
    have new := step f j access old addr data
    refine ⟨(old.append new).congr fun i => ?_,new.congr fun i => by simp [s,F]⟩
    simp [F,Batch.row,blocks,List.ofFn_succ,Writes.columns,Writes.Trace.pair]

end Uxn.ZK.Proof.Universal.Producer.Peripherals

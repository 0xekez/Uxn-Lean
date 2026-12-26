import ZKVM.Proof.Universal.Producer.Peripherals.Radix

/-! Bridge from CPU-order transactions to the address-order matrix.
The sort reads address bits exclusively from the actual records. -/
namespace Uxn.ZK.Proof.Universal.Producer.Peripherals
open Compute Uxn.ZK.Proof.Stream Geometry Arithmetic AdjacentAir Adjacent

variable {I : Type} {e : Uxn.ZK.Proof.Stream.Source I} {u : Env I} {h : I → Nat}

theorem asStream {w : (i : I) → Fin (2^h i) → Bits}
    (tab : Batch.Table e (fun i x => w i (index x))) :
    Stream.Produces e (fun i => records (List.ofFn (w i))) := by
  have run := tab.emit (w := fun i x => Compiler.frame (w i (index x))) (Params.empty _)
    (fun _ _ _ _ data => framed data)
  refine run.congr fun i => ?_
  simp only [records,Batch.order,List.flatMap_def,List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext j
  change Compiler.frame (w i (index (row _ j))) = Compiler.frame (w i j)
  exact congrArg (fun y => Compiler.frame (w i y)) (index_row (h := h i) j)

theorem finiteCount {n : I → Nat} (a : Count u n) {k : Nat} (lt : ∀ i, n i < k) : Fixed u n :=
  ⟨_,k,a,fun i => by simpa using (lt i).le,
    fun i j eq => by simpa using congrArg List.length eq⟩

abbrev Prepared (h : I → Nat) := (i : I) → Memory.Prepared (h i)
abbrev EntryTable (e : Uxn.ZK.Proof.Stream.Source I) {h : I → Nat}
    (v : (i : I) → Fin (2^h i) → Entry) :=
  Batch.Table e (fun i x => entry (h i) (v i (index x)))

variable {p : Prepared h}

theorem chronological (params : Params e u)
    (time : Batch.Table e (fun i x => accessRegister.put ((p i).time (index x)))) :
    EntryTable e (fun i => (p i).events 0) := by
  refine time.map params ?_
  intro J z g a _ addr data
  refine (data.pair addr).congr fun i => ?_
  have eq : digits (h (g i)) (index (a i)).val = List.ofFn (a i) :=
    congrArg List.ofFn (row_index (a i))
  simp only [entry,Memory.Prepared.events,if_true,eq]

theorem ordered (params : Params e u) (height : Count u h)
    {x : I → PublicInput} {rs : I → List Sample}
    (ok : ∀ i, (p i).Correct (x i) (rs i))
    (time : EntryTable e (fun i => (p i).events 0)) :
    EntryTable e (fun i => (p i).events 1) := by
  let xs := fun i => List.ofFn ((p i).events 0)
  let key := fun i => entry (h i)
  have data : Stream.Produces e (fun i => pack (xs i) (key i)) := by
    refine (asStream (w := fun i j => key i ((p i).events 0 j)) time).congr fun i => ?_
    simp only [records,xs,pack,List.flatMap_def,List.map_ofFn,Function.comp_def]
  have narrow : Narrow e.toClock xs key :=
    ⟨_,(Poly.const 69).add (params.size height.bound),fun _ _ _ => (entry_length ..).le⟩
  have sorted : Stream.Produces e (fun i => pack (Radix.order address (xs i) 17) (key i)) := by
    refine Radix.stream params (Count.const _ 17) data narrow ?_
    intro J a g t y _ idx lt _ bits
    have access := Fixed.get (x := fun i => (y i).1) accessRegister bits.first
    exact (access.pair (finiteCount idx lt)).bit (fun p => p.1.addr.code.testBit p.2)
  refine asTable (w := fun i j => key i ((p i).events 1 j)) params height
    ⟨_,(Poly.const 69).add (params.size height.bound),fun _ _ => (entry_length ..).le⟩ ?_
  refine sorted.congr fun i => ?_
  have eq : Radix.order address (xs i) 17 = List.ofFn ((p i).events 1) := by
    rw [show xs i = _ from (p i).chronological,radix_eq]
    exact (ok i).ordered.symm
  rw [eq]
  simp only [records,pack,List.flatMap_def,List.map_ofFn,Function.comp_def]

end Uxn.ZK.Proof.Universal.Producer.Peripherals

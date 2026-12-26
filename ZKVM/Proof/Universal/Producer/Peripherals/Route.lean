import ZKVM.Proof.Universal.Producer.Peripherals.Placement

/-! Stable partition, synchronized read of the leftovers, and one
address sort realize the placement without indexing a long list. -/
namespace Uxn.ZK.Proof.Universal.Producer.Peripherals.Argument
open Compute Uxn.ZK.Proof.Stream Geometry Arithmetic AdjacentAir Arguments
open PublicData (key)
open ArgumentSlots (Requests merge fill leftover)
open Uxn.ZK.Proof.Sources (Header)
open Proximity (VectorBits)

variable {I : Type} {e : Uxn.ZK.Proof.Stream.Source I} {u : Env I} {c h n d : I → Nat}
    {x : I → PublicInput} {rs : I → Requests}

def stored (h d : Nat) (rs : Requests) (a : VectorBits h) := value d (item (h := h) rs a)

def record (h d : Nat) (rs : Requests) (j : Fin (2^h)) :=
  Batch.record (stored h d rs) (atIndex rs j)

theorem partitioned (data : Reported e h d rs) :
    Batch.Table e (fun i (a : Geometry.Row (h i)) => record _ (d i) (rs i) (Adjacent.index a)) := by
  let v := fun i => stored (h i) (d i) (rs i)
  have input : Batch.Table e v := data
  let xs := fun i => Batch.order (h i)
  let empty := fun i (x : VectorBits (h i)) => (item (h := h i) (rs i) x).isNone
  have size := input.small.narrow input.dim xs
  have left := Stream.Produces.filter (p := empty) (Params.empty e) input.data size
    (fun g a _ _ bits => bits.second.empty.congr fun _ => by simp [v,stored,empty])
  have right := Stream.Produces.filter (p := fun i a => !empty i a) (Params.empty e) input.data size
    (fun g a _ _ bits => (bits.second.empty.unary (!·)).congr fun _ => by simp [v,stored,empty])
  obtain ⟨u,p,num⟩ := input.dim.params
  refine asTable (w := fun i => record (h i) (d i) (rs i)) p num ?_ ?_
  · obtain ⟨_,bound,le⟩ := size
    exact ⟨_,bound,fun i _ => le i _ (Batch.mem _)⟩
  refine (left.append right).congr fun i => ?_
  have eq : pack (order (h i) (rs i)) (Batch.record (v i)) =
      records (List.ofFn (record (h i) (d i) (rs i))) := by
    rw [← atIndex_list]
    simp only [pack,records,List.flatMap_def,List.map_ofFn,Function.comp_def,v,record]
    rfl
  rw [← eq]
  simp only [order,grouped,pack,List.flatMap_append,empty]
  rfl

theorem padded (grid : Grid e u c h) (head : Header e n x) (len : ∀ i, (rs i).length = 2^h i)
    (sub : ∀ i, ((rs i).filterMap id).Sublist (table (x i)))
    (fits : ∀ i, (table (x i)).length ≤ 2^h i)
    (data : Reported e h (fun i => (x i).logSteps) rs) :
    Batch.Table e (fun i (a : Geometry.Row (h i)) =>
      value (x i).logSteps ((unused (rs i) (table (x i)))[(Adjacent.index a).val]?)) := by
  let ys := fun i => unused (rs i) (table (x i))
  let xs := fun i => (ys i).map (key (x i).logSteps)
  have extra : Stream.Produces e (fun i => records (xs i)) :=
    (leftovers head sub (actual head len data)).congr fun _ => by
      simp only [xs,ys,unused,records,pack,List.flatMap_map]
  have bounds (i : I) : (xs i).length ≤ 2^h i := by
    have eq := (ArgumentSlots.leftover_perm (sub i)).length_eq
    rw [List.length_append] at eq
    rw [show (xs i).length = (ys i).length from List.length_map _]
    unfold ys unused
    have := fits i
    omega
  have short : Narrow e.toClock xs (fun _ => id) := by
    refine ⟨_,((Poly.const 2).mul head.log.poly).add (Poly.const 10),?_⟩
    intro i a m
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp m
    exact (key_len ..).le
  have pad := Batch.Table.pad grid.params grid.height grid.privateRows (Computes.const _ [])
    extra bounds short
  refine pad.map grid.params ?_
  intro J a g b _ _ bits
  refine bits.congr fun i => ?_
  have eq : Additive.Entropy.number (b i) = (Adjacent.index (b i)).val := by
    have m := congrArg Additive.Entropy.number (Adjacent.row_index (b i))
    exact m.symm.trans (Routing.number_bits (Adjacent.index (b i)).isLt)
  change (xs (g i))[Additive.Entropy.number (b i)]?.getD [] = _
  rw [eq]
  simp only [xs,ys,List.getElem?_map]
  cases (unused (rs (g i)) (table (x (g i))))[(Adjacent.index (b i)).val]? <;> rfl

theorem route (grid : Grid e u c h) (head : Header e n x) (len : ∀ i, (rs i).length = 2^h i)
    (sub : ∀ i, ((rs i).filterMap id).Sublist (table (x i)))
    (fits : ∀ i, (table (x i)).length ≤ 2^h i)
    (data : Reported e h (fun i => (x i).logSteps) rs) :
    Reported e h (fun i => (x i).logSteps) (fun i => fill (table (x i)) (rs i)) := by
  let d := fun i => (x i).logSteps
  let output := fun i => stored (h i) (d i) (fill (table (x i)) (rs i))
  let place := fun i (j : Fin (2^h i)) => Batch.record (output i) (atIndex (rs i) j)
  have packed : Batch.Table e (fun i (a : Geometry.Row (h i)) => place i (Adjacent.index a)) := by
    refine (Batch.Table.zip (partitioned data) (padded grid head len sub fits data)).map grid.params ?_
    intro J a g b _ _ bits
    refine (bits.first.first.pair (bits.first.second.empty.ite bits.second bits.first.second)).congr ?_
    intro i
    simp only [Batch.record,stored,value_empty,place,output,d,at_position _ _ (len _)]
    split <;> rfl
  refine Batch.Table.gather (v := output) (xs := fun i => order (h i) (rs i))
    (grid.params.counter grid.height)
    ⟨_,((Poly.const 2).mul head.log.poly).add (Poly.const 10),fun _ _ => value_length ..⟩
    ?_ (fun i => perm (rs i))
  refine (asStream (w := place) packed).congr ?_
  intro i
  rw [← atIndex_list]
  change _ = pack (List.ofFn (fun j : Fin (2^h i) => (atIndex (rs i) j : VectorBits (h i))))
    (Batch.record (output i))
  simp only [place,records,pack,List.flatMap_def,List.map_ofFn,Function.comp_def]
  rfl

end Uxn.ZK.Proof.Universal.Producer.Peripherals.Argument

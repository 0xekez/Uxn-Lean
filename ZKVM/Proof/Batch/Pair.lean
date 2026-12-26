import ZKVM.Proof.Batch.Merge

/-! The low bit is the fast coordinate. Store the previous symbol
and emit one record on every high member of a pair. -/
namespace Uxn.ZK.Proof.Batch
open Compiler Compute Uxn.ZK.Proof.Stream Proximity

def paired {d : Nat} (v : VectorBits (d+1) → Bits) (x : VectorBits d) :=
  pair (v (Cube.push false x)) (v (Cube.push true x))

section
variable {d : Nat} (v : VectorBits (d+1) → Bits)

private def prev : Nat → Bits
  | 0 => []
  | j+1 => v (Routing.bits (d+1) j)

private def yieldRow (x : VectorBits (d+1)) :=
  if x 0 then frame (record (paired v) (tail x)) else []

private theorem together : (order (d+1)).flatMap (yieldRow v) = encode (paired v) := by
  rw [split,List.flatMap_assoc]
  apply List.flatMap_congr
  intro x _
  simp [yieldRow,Cube.push,tail]

private theorem hit (j : Nat) :
    let x := Routing.bits (d+1) j
    yieldRow v x = if x 0 then frame (pair (List.ofFn x).tail (pair (prev v j) (v x))) else [] := by
  intro x
  unfold yieldRow
  split
  · next h =>
    have top : j % 2 = 1 := of_decide_eq_true (by
      simpa only [x,Routing.bits,Fin.val_zero,Nat.testBit_zero] using h)
    have equal : x = Cube.push true (Routing.bits d (j/2)) := by
      rw [Ending.push_bits,Bool.toNat_true,show 2*(j/2)+1 = j by omega]
    have odd : prev v j = v (Cube.push false (Routing.bits d (j/2))) := by
      rw [Ending.push_bits,Bool.toNat_false]
      conv => lhs; rw [show j = 2*(j/2)+1 by omega]
      rfl
    rw [equal,odd,push,tail_push]
    rfl
  · rfl

private theorem chunks :
    blocks (fun j : Fin (2^(d+1)) => yieldRow v (Routing.bits (d+1) j.val)) =
      encode (paired v) := by
  rw [← together,order,List.flatMap_def,List.map_ofFn]
  rfl

end

namespace Table
variable {I : Type} {e : Source I} {d : I → Nat}
  {v : (i : I) → VectorBits (d i+1) → Bits}

theorem adjacent (p : Table e v) : Table e (fun i => paired (v i)) := by
  have dim : Counter e d := by
    obtain ⟨u,a,h⟩ := p.dim.params
    exact a.counter (h.pred.congr fun _ => by simp)
  obtain ⟨l,size,le⟩ := p.small
  have short : Small e.toClock (fun i => 2^(d i+1)) (fun i => prev (v i)) := by
    refine ⟨_,size,fun i j _ => ?_⟩
    cases j
    · exact Nat.zero_le _
    · exact le i _
  have both : Compact e.toClock (fun i => paired (v i)) := by
    refine ⟨_,(((Poly.const 2).mul size).add (Poly.const 1)).add size,fun i x => ?_⟩
    simp only [paired,pair_length]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (le i _)) _) (le i _)
  let row := fun i (j : Fin (2^(d i+1))) => record (v i) (Routing.bits (d i+1) j.val)
  let out := fun i (j : Fin (2^(d i+1))) => yieldRow (v i) (Routing.bits (d i+1) j.val)
  have read : Stream.Produces e (fun i => records (List.ofFn (row i))) := by
    refine p.data.congr fun i => ?_
    simp only [encode,pack,records,List.flatMap_def,order,List.map_ofFn,row,Function.comp_def]
  have input : PerRow e.toClock (fun i => 2^(d i+1)) (fun i j => (row i j).length) := by
    obtain ⟨_,h,k⟩ := p.small.narrow p.dim (fun i => order (d i+1))
    exact (h.map Sigma.fst).mono fun j => k j.1 _ (mem _)
  have run : Stream.Produces e (fun i => pair (blocks (out i)) (prev (v i) (2^(d i+1)))) := by
    refine Stream.Produces.scan (Stream.Produces.const _ []) read p.rows short input ?_
    intro J a f j _ old data
    have addr := data.first
    have word := data.second
    have emit := (addr.head (fun b => b.getD false)).ite
      (framed (addr.tail.pair (old.pair word))) (Computes.const a [])
    refine (emit.pair word).congr fun z => ?_
    simp only [out,hit,prev,List.ofFn_succ,List.head?_cons,Option.getD_some]
  exact ⟨dim,both,run.first.congr fun i => chunks (v i)⟩

theorem zip {v w : (i : I) → VectorBits (d i) → Bits} (p : Table e v) (q : Table e w) :
    Table e (fun i x => pair (v i x) (w i x)) := by
  have eq : (fun i => paired (merge (v i) (w i))) = fun i x => pair (v i x) (w i x) := by
    funext i x
    rw [paired,lo,hi]
  exact eq ▸ (p.interleave q).adjacent

end Table
end Uxn.ZK.Proof.Batch

import ZKVM.Proof.Batch.Generate

/-! Interleave two tables by tagging and sorting. -/
namespace Uxn.ZK.Proof.Batch
open Compiler Compute Uxn.ZK.Proof.Stream Proximity

def tail {d : Nat} (x : VectorBits (d+1)) := Fin.tail (α := fun _ => Bool) x

@[simp] theorem tail_push {d : Nat} (b : Bool) (x : VectorBits d) : tail (Cube.push b x) = x :=
  Fin.tail_cons (α := fun _ => Bool) b x

def merge {d : Nat} (v w : VectorBits d → Bits) (i : VectorBits (d+1)) :=
  if i 0 then w (tail i) else v (tail i)

@[simp] theorem lo {d : Nat} (v w : VectorBits d → Bits) (x : VectorBits d) :
    merge v w (Cube.push false x) = v x := by simp [merge,Cube.push,tail]

@[simp] theorem hi {d : Nat} (v w : VectorBits d → Bits) (x : VectorBits d) :
    merge v w (Cube.push true x) = w x := by simp [merge,Cube.push,tail]

namespace Table
variable {I : Type} {e : Source I} {d : I → Nat}
  {v w : (i : I) → VectorBits (d i) → Bits}

theorem interleave (p : Table e v) (q : Table e w) :
    Table e (fun i => merge (v i) (w i)) := by
  have size : Compact e.toClock (fun i => merge (v i) (w i)) := by
    obtain ⟨_,s,hs⟩ := p.small
    obtain ⟨_,t,ht⟩ := q.small
    refine ⟨_,s.add t,fun i x => ?_⟩
    simp only [merge]
    split
    · exact (ht i _).trans (Nat.le_add_left ..)
    · exact (hs i _).trans (Nat.le_add_right ..)
  refine gather p.dim.succ size ?_ (fun i => siblings (d i))
  simp only [pack,List.flatMap_append,List.flatMap_map]
  apply Stream.Produces.append
  · refine p.emit (Params.empty e) ?_
    intro J a f x _ addr data
    simp only [record,push,lo]
    exact framed ((addr.cons false).pair data)
  · refine q.emit (Params.empty e) ?_
    intro J a f x _ addr data
    simp only [record,push,hi]
    exact framed ((addr.cons true).pair data)

end Table
end Uxn.ZK.Proof.Batch

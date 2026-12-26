import ZKVM.Proof.Batch.Table

/-! Apply a uniform row operation and optionally relocate its result. -/
namespace Uxn.ZK.Proof.Batch
open Compiler Compute Uxn.ZK.Proof.Stream Proximity

variable {I : Type} {e : Source I} {u : Env I} {d : I → Nat}
  {v w : (i : I) → VectorBits (d i) → Bits}

def Local (u : Env I) {d : I → Nat} (v w : (i : I) → VectorBits (d i) → Bits) :=
  ∀ {J : Type} {a : Env J} (f : J → I) (x : (j : J) → VectorBits (d (f j))),
    Access u a f → Computes a (fun j => List.ofFn (x j)) →
    Computes a (fun j => v (f j) (x j)) → Computes a (fun j => w (f j) (x j))

namespace Table

theorem compact (p : Table e v) (params : Params e u) (step : Local u v w) :
    Compact e.toClock w := by
  let R := (i : I) × VectorBits (d i)
  let data := fun r : R => pair (u.data r.1) (record (v r.1) r.2)
  have size : Poly (fun r : R => e.scale r.1) (fun r => (data r).length) := by
    obtain ⟨_,h,le⟩ := p.small.narrow p.dim (fun i => order (d i))
    have head := ((Poly.const 2).mul (params.size u.small)).add (Poly.const 1)
    refine ((head.add h).map (fun r : R => r.1)).mono ?_
    intro r
    rw [show data r = _ from rfl,pair_length]
    exact Nat.add_le_add_left (le r.1 _ (mem r.2)) _
  let a : Env R := ⟨_,_,size⟩
  have h : Computes a (fun r => pair (u.data r.1) (record (v r.1) r.2)) := Computes.data _
  have access : Access u a Sigma.fst := ⟨h.first,params.scale.map _⟩
  obtain ⟨k,b⟩ := (step Sigma.fst Sigma.snd access h.second.first h.second.second).small
  exact ⟨_,Poly.power k,fun i x => b ⟨i,x⟩⟩

theorem emit (p : Table e v) (params : Params e u) (step : Local u v w) :
    Stream.Produces e (fun i => (order (d i)).flatMap (w i)) :=
  Stream.Produces.emit params p.data (p.small.narrow p.dim (fun i => order (d i)))
    (fun a x access _ h => step a x access h.first h.second)

theorem map (p : Table e v) (params : Params e u) (step : Local u v w) : Table e w := by
  refine ⟨p.dim,p.compact params step,?_⟩
  refine Stream.Produces.transform params p.data (p.small.narrow p.dim (fun i => order (d i))) ?_
  intro J a f x access _ h
  exact h.first.pair (step f x access h.first h.second)

theorem relocate (p : Table e v) (params : Params e u)
    (σ : (i : I) → Equiv.Perm (VectorBits (d i)))
    (index : Local u v (fun i x => List.ofFn (σ i x)))
    (step : Local u v (fun i x => w i (σ i x))) : Table e w := by
  have small : Compact e.toClock w := by
    obtain ⟨t,h,le⟩ := p.compact (w := fun i x => w i (σ i x)) params step
    exact ⟨_,h,fun i x => by simpa using le i ((σ i).symm x)⟩
  refine gather (xs := fun i => (order (d i)).map (σ i)) p.dim small ?_ (fun i => perm (σ i))
  simp only [pack,List.flatMap_map]
  refine p.emit params ?_
  intro J a f x access addr data
  exact framed ((index f x access addr data).pair (step f x access addr data))

end Table
end Uxn.ZK.Proof.Batch

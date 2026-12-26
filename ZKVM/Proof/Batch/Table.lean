import ZKVM.Proof.Batch.Filter

/-!
A table has a polynomial address width and polynomial-size entries.
The number of entries itself need only fit the long input budget.
-/
namespace Uxn.ZK.Proof.Batch
open Compiler Compute Uxn.ZK.Proof.Stream Proximity

variable {I J : Type} {e : Source I} {a : Source J} {d : I → Nat}
  {v : (i : I) → VectorBits (d i) → Bits}

def Compact (c : Clock I) {d : I → Nat} (v : (i : I) → VectorBits (d i) → Bits) :=
  ∃ t, Poly c.scale t ∧ ∀ i x, (v i x).length ≤ t i

theorem Compact.pull (p : Compact e.toClock v) {f : J → I} (l : Link e a f) :
    Compact a.toClock (fun j => v (f j)) := by
  obtain ⟨t,h,le⟩ := p
  exact ⟨_,h.comp f l.scale,fun j => le (f j)⟩

theorem Compact.narrow (p : Compact e.toClock v)
    (dim : Counter e d) (xs : (i : I) → List (VectorBits (d i))) :
    Narrow e.toClock xs (fun i => record (v i)) := by
  obtain ⟨t,h,le⟩ := p
  refine ⟨_,(((Poly.const 2).mul dim.poly).add (Poly.const 1)).add h,?_⟩
  intro i x _
  simp only [record,pair_length,List.length_ofFn]
  exact Nat.add_le_add_left (le i x) _

def encode {d : Nat} (v : VectorBits d → Bits) := pack (order d) (record v)

structure Table (e : Source I) {d : I → Nat} (v : (i : I) → VectorBits (d i) → Bits) :
    Prop where
  dim : Counter e d
  small : Compact e.toClock v
  data : Stream.Produces e (fun i => encode (v i))

namespace Table

theorem pull (p : Table e v) {f : J → I} (l : Link e a f) :
    Table a (fun j => v (f j)) :=
  ⟨p.dim.pull l,p.small.pull l,p.data.pull l⟩

theorem rows (p : Table e v) : Fits e.toClock (fun i => 2^d i) :=
  (Stream.Produces.rows (xs := fun i => order (d i)) (f := fun i => record (v i))
    p.data).mono fun _ => (length _).ge

theorem gather {xs : (i : I) → List (VectorBits (d i))}
    (dim : Counter e d) (small : Compact e.toClock v)
    (input : Stream.Produces e (fun i => pack (xs i) (record (v i))))
    (perm : ∀ i, (xs i).Perm (order (d i))) : Table e v := by
  let state := fun i j => pack (sort (xs i) j) (record (v i))
  have space : Bounded e.toClock d state := by
    refine ⟨_,input.fits,fun i j _ => ?_⟩
    exact ((preserves (xs i) j).flatMap_right (fun x => frame (record (v i) x))).length_eq.le
  have done : Stream.Produces e (fun i => state i (d i)) := by
    refine dim.iterate state input space ?_
    intro J a f t access idx lt data
    exact sift (xs := fun j => sort (xs (f j)) (t j)) (v := fun j => v (f j)) idx lt data
      ((small.pull access).narrow (dim.pull access) _)
  exact ⟨dim,small,done.congr fun i => by simp only [state,canonical (perm i),encode]⟩

end Table
end Uxn.ZK.Proof.Batch

import ZKVM.Proof.Batch.Map

/-!
Generate addresses by inserting one low bit per pass. This also
covers dimension zero, with a single record at the empty address.
-/
namespace Uxn.ZK.Proof.Batch
open Compiler Compute Uxn.ZK.Proof.Stream Proximity

@[simp] theorem push {d : Nat} (b : Bool) (x : VectorBits d) :
    List.ofFn (Cube.push b x) = b :: List.ofFn x := by
  rw [List.ofFn_succ]
  simp [Cube.push]

def blank (d : Nat) := encode (fun _ : VectorBits d => [])

theorem blank_length (d : Nat) :
    (blank d).length = 2^d * (2*(2*d+1)+1) := by
  simp [blank,encode,pack,List.length_flatMap,record,List.map_const']

namespace Table
variable {I : Type} {e : Source I} {u : Env I} {d : I → Nat}
  {v : (i : I) → VectorBits (d i) → Bits}

private theorem grow (p : Table e (fun i (_ : VectorBits (d i)) => [])) :
    Stream.Produces e (fun i => blank (d i+1)) := by
  simp only [blank,encode,pack,split,List.flatMap_assoc,List.flatMap_cons,List.flatMap_nil,
    List.append_nil]
  refine p.emit (Params.empty e) ?_
  intro J a f x _ addr data
  simp only [record,push]
  exact (framed ((addr.cons false).pair data)).append (framed ((addr.cons true).pair data))

theorem empty (dim : Counter e d) (rows : Fits e.toClock (fun i => 2^d i)) :
    Table e (fun i (_ : VectorBits (d i)) => []) := by
  refine ⟨dim,⟨_,Poly.const 0,fun _ _ => le_rfl⟩,?_⟩
  refine dim.iterate (fun _ t => blank t) (Stream.Produces.const _ (blank 0)) ?_ ?_
  · have s := ((Poly.const 2).mul dim.poly).add (Poly.const 1)
    refine ⟨_,rows.mul (((Poly.const 2).mul s).add (Poly.const 1)),?_⟩
    intro i j le
    rw [blank_length]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) le) (by omega)
  intro J a f t _ idx _ prev
  exact grow (d := t) ⟨idx,⟨_,Poly.const 0,fun _ _ => le_rfl⟩,prev⟩

theorem generate (params : Params e u) (dim : Counter e d)
    (rows : Fits e.toClock (fun i => 2^d i))
    (step : ∀ {J : Type} {a : Env J} (f : J → I) (x : (j : J) → VectorBits (d (f j))),
      Access u a f → Computes a (fun j => List.ofFn (x j)) → Computes a (fun j => v (f j) (x j))) :
    Table e v :=
  (empty dim rows).map params (fun f x access addr _ => step f x access addr)

end Table
end Uxn.ZK.Proof.Batch

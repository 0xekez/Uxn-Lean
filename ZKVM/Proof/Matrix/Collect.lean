import ZKVM.Proof.Butterfly.Coset

/-! Collect polynomially many columns into fixed-width blocks at each address. -/
namespace Uxn.ZK.Proof.Batch
open Compiler Compute Uxn.ZK.Proof.Stream Proximity
open private partial_length from ZKVM.Proof.Arithmetic.Blocks

variable {I : Type} {e : Source I} {u : Env I} {d k w : I → Nat}

theorem block_eq {k : Nat} (f : Fin k → Bits) : Columns.block f = blocks f := by
  rw [Columns.block,List.flatMap_def,blocks,List.ofFn_eq_map]

theorem Table.eq {v z : (i : I) → VectorBits (d i) → Bits}
    (p : Table e v) (h : ∀ i x, v i x = z i x) : Table e z :=
  (funext (fun i => funext (h i)) : v = z) ▸ p

theorem Table.collect (params : Params e u) (dim : Count u d)
    (rows : Fits e.toClock (fun i => 2^d i)) (num : Count u k) (width : Poly u.scale w)
    (v : (i : I) → Fin (k i) → VectorBits (d i) → Bits)
    (len : ∀ i j x, (v i j x).length = w i)
    (each : ∀ {J : Type} {a : Source J} {z : Env J} (g : J → I)
      (j : (x : J) → Fin (k (g x))), Link e a g → Params a z → Access u z g →
      Count z (fun x => (j x).val) → Table a (fun x => v (g x) (j x))) :
    Table e (fun i x => blocks (fun j => v i j x)) := by
  let part := fun i t x => ((List.ofFn fun j => v i j x).take t).flatten
  have start : Table e (fun i => part i 0) := empty (params.counter dim) rows
  have work : Table e (fun i => part i (k i)) := by
    refine Table.iterate (params.counter num) part start
      ⟨_,params.size (num.bound.mul width),?_⟩ ?_
    · intro i t le x
      simp only [part]
      rw [partial_length (fun j => len i j x) le]
      exact Nat.mul_le_mul_right _ le
    intro J a g t link idx lt prev
    obtain ⟨z,sub,access,pos⟩ := (params.pull link).extend idx.read (by simpa using idx.poly)
    have next := each g (fun x => ⟨t x,lt x⟩) link sub ((Access.map u g).trans access) pos
    refine (prev.zip next).map sub ?_
    intro K r f y _ _ data
    refine (data.first.append data.second).congr fun q => ?_
    have hi : t (f q) < (List.ofFn fun j => v (g (f q)) j (y q)).length := by simp [lt]
    simp only [part,List.take_succ_eq_append_getElem hi,List.flatten_append,
      List.flatten_singleton,List.getElem_ofFn]
  exact work.eq fun i x => by simp [part,blocks,List.take_of_length_le]

end Uxn.ZK.Proof.Batch

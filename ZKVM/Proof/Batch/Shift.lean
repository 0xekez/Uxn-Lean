import ZKVM.Proof.Batch.Pair

/-! The translated neighbours used by the algebraic layout. -/
namespace Uxn.ZK.Proof.Batch
open Compiler Compute Uxn.ZK.Proof.Stream Proximity
variable {I : Type} {e : Source I} {u : Env I} {d : I → Nat}
  {v : (i : I) → VectorBits (d i) → Bits}

theorem bitsXor {x y : (i : I) → VectorBits (d i)}
    (p : Computes u (fun i => List.ofFn (x i)))
    (q : Computes u (fun i => List.ofFn (y i))) :
    Computes u (fun i => List.ofFn (xorBits (x i) (y i))) := by
  have dim : Count u d := p.length.congr fun _ => by simp
  refine Compute.ofFn dim _ ?_
  intro J a f j access idx
  exact ((p.pull access).lookup j idx).binary ((q.pull access).lookup j idx) xor

theorem Table.shift (p : Table e v) (params : Params e u)
    {mask : (i : I) → VectorBits (d i)} (known : Computes u (fun i => List.ofFn (mask i))) :
    Table e (fun i x => v i (xorBits x (mask i))) := by
  refine p.relocate params (fun i => Cube.flip (mask i)) ?_ ?_
  · intro J a f x access addr _
    exact bitsXor addr (known.pull access)
  · intro J a f x _ _ data
    exact data.congr fun j => by
      change v _ _ = v _ (xorBits (xorBits _ _) _)
      rw [Cube.cancel_bits]

theorem Table.neighbour (p : Table e v) (params : Params e u)
    {mask : (i : I) → VectorBits (d i)} (known : Computes u (fun i => List.ofFn (mask i))) :
    Table e (fun i x => pair (v i x) (v i (xorBits x (mask i)))) :=
  p.zip (p.shift params known)

end Uxn.ZK.Proof.Batch

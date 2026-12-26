import ZKVM.Proof.Folding.Slots

/-! Move between two adjacent rows and one row containing both. -/
namespace Uxn.ZK.Proof.Folding
open Compiler Compute Proximity Uxn.ZK.Proof.Stream
variable {I : Type} {e : Source I} {m d : I → Nat}
  {v : (i : I) → VectorBits (m i) → Bits}
  {pick : (i : I) → VectorBits (d i) → Bool → VectorBits (m i)}

private theorem sizes
    (addr : ∀ i x b, List.ofFn (pick i x b) = b :: List.ofFn x) :
    m = fun i => d i+1 := by
  funext i
  simpa only [List.length_ofFn,List.length_cons] using
    congrArg List.length (addr i (fun _ => false) false)

theorem adjacent (addr : ∀ i x b, List.ofFn (pick i x b) = b :: List.ofFn x)
    (p : Batch.Table e v) :
    Batch.Table e (fun i x => pair (v i (pick i x false)) (v i (pick i x true))) := by
  have eq := sizes addr
  subst m
  have h (i : I) (x : VectorBits (d i)) (b : Bool) : Cube.push b x = pick i x b :=
    List.ofFn_injective ((Batch.push b x).trans (addr i x b).symm)
  exact p.adjacent.eq fun i x => by simp only [Batch.paired,h]

end Uxn.ZK.Proof.Folding

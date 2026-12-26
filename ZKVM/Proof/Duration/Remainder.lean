import ZKVM.Proof.Duration.Compare

/-! Combine the initial writes and the private execution's writes in channel order. -/
namespace Uxn.ZK.Proof.Circuits.Writes
open Compiler Compute Uxn.ZK.Proof.Stream Sources
variable {I : Type} {e : Source I} {x y : I → List Host.Write}

theorem length (a : Writes e x) : Stream.Produces e (fun i => unary (x i).length) := by
  refine (Register.write.flat (xs := x) a (fun _ => [true])).congr ?_
  intro i
  generalize x i = l
  induction l with
  | nil => rfl
  | cons _ _ ih => rw [List.flatMap_cons,ih,List.length_cons,unary_succ]; rfl

theorem bits (a : Writes e x) : Stream.Produces e (fun i => Sources.writes (x i)) :=
  (a.length.append (Stream.Produces.const e [false])).append
    (Register.write.flat (xs := x) a Code.writeBits)

theorem append (a : Writes e x) (b : Writes e y) : Writes e (fun i => x i ++ y i) :=
  (Stream.Produces.append (x := fun i => marked (x i)) (y := fun i => marked (y i)) a b).congr
    fun _ => (marked_append ..).symm

end Uxn.ZK.Proof.Circuits.Writes

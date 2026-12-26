import ZKVM.Proof.DrawMachine.Roles

/-! Concatenate the original columns and the auxiliary wires at each row. -/
namespace Uxn.ZK.Proof.Instructions
open Proximity

abbrev Inputs {I : Type} (A : I → Type) (f : I → Binary) (d : I → Nat) :=
  (i : I) → A i → VectorBits (d i) → (f i).K

abbrev Matrix {I : Type} (f : I → Binary) (d n : I → Nat) :=
  Inputs (fun i => Fin (n i)) f d

end Uxn.ZK.Proof.Instructions

namespace Uxn.ZK.Proof.Batch
open Compute Proximity Uxn.ZK.Proof.Stream

theorem row_append {m n d : Nat} {f : Binary} (v : Fin m → VectorBits d → f.K)
    (w : Fin n → VectorBits d → f.K) (x : VectorBits d) :
    row f (fun j => Fin.append v w j x) =
      row f (fun j => v j x) ++ row f (fun j => w j x) := by
  simp only [row,blocks]
  rw [List.ofFn_add,List.flatten_append]
  refine congrArg₂ (· ++ ·) (congrArg List.flatten ?_) (congrArg List.flatten ?_)
  · apply congrArg List.ofFn
    funext j
    change f.write (Fin.append v w (Fin.castAdd n j) x) = _
    rw [Fin.append_left]
  · simp only [Fin.append_right]

theorem Matrix.append {I : Type} {e : Source I} {f : I → Binary} {m n d : I → Nat}
    {v : Instructions.Matrix f d m} {w : Instructions.Matrix f d n}
    (a : Matrix e f v) (b : Matrix e f w) :
    Matrix e f (fun i => Fin.append (v i) (w i)) := by
  refine (Table.zip a b).map (Params.empty e) ?_
  intro J u g x _ _ data
  exact (data.first.append data.second).congr fun _ => (row_append ..).symm

end Uxn.ZK.Proof.Batch

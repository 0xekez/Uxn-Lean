import ZKVM.Proof.Protocol.Dispatch
import ZKVM.Proof.Proximity.Calls

/-! Each opened row contains one fixed-width field element per column
followed by the salt. A column index determines its bit offset. -/
namespace Uxn.ZK.Proof.Columns
open Proximity

variable {k : Nat}

def block (v : Fin k → Bits) := (List.finRange k).flatMap v

theorem segment (v : Fin k → Bits) {l : Nat} (size : ∀ a, (v a).length = l) (a : Fin k)
    (t : Bits) : ∃ u, (block v ++ t).drop (a.val*l) = v a ++ u := by
  induction k with
  | zero => exact Fin.elim0 a
  | succ k ih =>
    rw [block,List.finRange_succ,List.flatMap_cons,List.flatMap_map,List.append_assoc]
    cases a using Fin.cases with
    | zero => simp
    | succ i =>
      rw [Fin.val_succ,Nat.succ_mul,Nat.add_comm,← List.drop_drop,List.drop_left' (size 0)]
      exact ih (v ∘ Fin.succ) (fun a => size _) i

abbrev Matrix (K : Type) (b k j : Nat) := Fin k → Position b j → K

def encodeRow (f : Binary) (w : Fin k → f.K) (salt : Bits) :=
  block (fun a => f.write (w a)) ++ salt

end Uxn.ZK.Proof.Columns

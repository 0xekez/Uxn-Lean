import ZKVM.Proof.FoldChecker.Cell
import ZKVM.Proof.FoldChecker.All

/-! Compare message lengths and separate the first message from the transcript. -/
namespace Uxn.ZK.Proof.Checking
open Compute Decoding Proximity Protocol Uxn.ZK.Proof.Stream

variable {I : Type} {u : Env I} {e : Source I} {n : I → Nat}

theorem sameCount {m : I → Nat} (a : Count u n) (b : Count u m) :
    Bit u (fun i => n i == m i) :=
  (a.eq b).congr fun i => by simp only [List.cons.injEq,and_true]; exact Bool.eq_iff_iff.mpr (by simp)

variable {m : I → Message} {ms : I → Prefix}

theorem Messages.split (q : Params e u) (a : Messages e u (fun i => m i :: ms i)) :
    Piece e u m ∧ Messages e u ms := by
  refine ⟨a.atIndex q (fun _ => ⟨0,Nat.succ_pos _⟩) (Count.const _ 0),a.length.pred,?_⟩
  intro J d v f j l r z idx
  exact a.read f (fun i => (j i).succ) l r z idx.succ

end Uxn.ZK.Proof.Checking

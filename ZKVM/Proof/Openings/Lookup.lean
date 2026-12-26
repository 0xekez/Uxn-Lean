import ZKVM.Proof.Rounds.Short
import ZKVM.Proof.Rounds.Space

/-! Choose one of a polynomial number of variable-length records.
The index stays short even when individual records contain tables. -/
namespace Uxn.ZK.Proof.Stream
open Compiler Compute

theorem Produces.get {I : Type} {e : Source I} {A : I → Type} {xs : (i : I) → List (A i)}
    {enc : (i : I) → A i → Bits} (h : Produces e (fun i => pack (xs i) (enc i)))
    (j : (i : I) → Fin (xs i).length) (idx : Counter e (fun i => (j i).val)) :
    Produces e (fun i => enc i ((xs i).get (j i))) := by
  let state := fun i t => pack ((xs i).drop t) (enc i)
  have step (i : I) (t : Nat) (lt : t < (xs i).length) :
      state i t = Compiler.pair (enc i (xs i)[t]) (state i (t+1)) := by
    unfold state
    rw [List.drop_eq_getElem_cons lt]
    rfl
  have bound : Bounded e.toClock (fun i => (j i).val) state := by
    refine ⟨_,h.fits,fun i t _ => ?_⟩
    have eq := congrArg (fun l => pack l (enc i)) (List.take_append_drop t (xs i))
    simp only [pack,List.flatMap_append] at eq
    unfold pack
    rw [← eq,List.length_append]
    exact Nat.le_add_left _ _
  have work : Produces e (fun i => state i (j i).val) := by
    refine idx.iterate state h bound ?_
    intro J a f t _ _ lt prev
    have eq := fun i => step (f i) (t i) ((lt i).trans (j (f i)).isLt)
    exact (prev.congr eq).second
  exact (work.congr (fun i => step _ _ (j i).isLt)).first

end Uxn.ZK.Proof.Stream

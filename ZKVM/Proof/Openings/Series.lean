import ZKVM.Proof.Openings.Lookup

/-! Concatenation of variable-length batches of oracle results.
One count is retained for the entire output. -/
namespace Uxn.ZK.Proof.Stream
open Compiler Compute

def series (xs : List Bits) := pair (unary xs.length) xs.flatten

theorem series_append (xs ys : List Bits) :
    series (xs ++ ys) =
    pair (unary xs.length ++ unary ys.length) (xs.flatten ++ ys.flatten) := by
  simp only [series,List.length_append,unary_add,List.flatten_append]

private theorem limit {v : List (List Bits)} {k : Nat} (le : ∀ x ∈ v, (series x).length ≤ k) :
    (series v.flatten).length ≤ 1 + v.length*k := by
  induction v with
  | nil => simp [series]
  | cons x xs ih =>
    have first := le _ (.head _)
    have rest := ih fun _ mem => le _ (.tail _ mem)
    simp only [List.flatten_cons,series,pair_length,unary_length,
      List.length_append,List.flatten_append,List.length_cons,Nat.succ_mul] at first rest ⊢
    omega

variable {I : Type} {e : Source I} {mode : Cost.Access} {g : I → Oracle}
  {xs ys : I → List Bits} {n : I → Nat}

theorem Produces.concat (a : Produces e (fun i => series (xs i)))
    (b : Produces e (fun i => series (ys i))) :
    Produces e (fun i => series (xs i ++ ys i)) :=
  ((a.first.append b.first).pair (a.second.append b.second)).congr
    (fun _ => (series_append ..).symm)

theorem Calls.concat (a : Calls e mode g (fun i => series (xs i)) g)
    (b : Calls e mode g (fun i => series (ys i)) g) :
    Calls e mode g (fun i => series (xs i ++ ys i)) g :=
  a.bind fun _ l x => (b.pull l).map fun _ r y => (x.pull r).concat y

theorem Calls.groups (num : Counter e n) (v : (i : I) → Fin (n i) → List Bits)
    (each : ∀ {J : Type} {a : Source J} (f : J → I) (j : (x : J) → Fin (n (f x))),
      Link e a f → Counter a (fun x => (j x).val) →
      Calls a mode (fun x => g (f x)) (fun x => series (v (f x) (j x))) (fun x => g (f x))) :
    Calls e mode g (fun i => series ((List.finRange (n i)).flatMap (v i))) g := by
  let state := fun i t => series (((List.ofFn (v i)).take t).flatten)
  let a := fun j : Row n => j.1
  have small : Poly (fun j => e.scale (a j)) (fun j => j.2.val) :=
    (num.poly.map a).mono (fun j => j.2.isLt.le)
  have len : Fits (e.toClock.map a) (fun j => (pair (unary j.2.val) (e.data (a j))).length) := by
    simp only [pair_length,unary_length]
    exact (Fits.small (((Poly.const 2).mul small).add (Poly.const 1))).add (e.fits.map a)
  let d : Source (Row n) := ⟨_,_,len⟩
  have both : Produces d (fun j => pair (unary j.2.val) (e.data (a j))) := Produces.data _
  have link : Link e d a := ⟨both.second,Poly.base,Fits.span _⟩
  have cost := (each a Sigma.snd link ⟨small,both.first⟩).fits
  obtain ⟨k,bound⟩ := cost.degree
  have size : Bounded e.toClock n state := by
    refine ⟨_,(Fits.const 1).add (Fits.left num.poly ((Fits.span e.toClock).mul (Poly.power k))),?_⟩
    intro i t le
    apply (limit (k := e.span i*(e.scale i+2)^k) ?_).trans
    · simp [le]
      exact Nat.mul_le_mul_right _ le
    intro x mem
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_take mem)
    exact bound ⟨i,j⟩
  have all : Calls e mode g (fun i => state i (n i)) g := by
    refine iterate num state (fun i _ => g i) (Produces.const _ (series [])) size ?_
    intro J a f t link idx lt prev
    have work := each f (fun j => ⟨t j,lt j⟩) link idx
    refine work.map ?_
    intro K z r l data
    refine ((prev.pull l).concat data).congr fun i => ?_
    have hi : t (r i) < (List.ofFn (v (f (r i)))).length := by simp [lt]
    simp [state,List.take_succ_eq_append_getElem hi]
  exact all.congr (fun i => by
    unfold state
    rw [List.take_of_length_le (by simp),List.ofFn_eq_map,List.flatMap_def]) (fun _ => rfl)

end Uxn.ZK.Proof.Stream

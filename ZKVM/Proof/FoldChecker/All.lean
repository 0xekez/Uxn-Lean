import ZKVM.Proof.FoldChecker.Lookup

/-! A polynomial number of universal tests can each make passes
over the public fields. The inner computation sees the loop index
as a short parameter along with the original short data. -/
namespace Uxn.ZK.Proof.Stream
open Compute
variable {I : Type} {e : Source I} {u : Env I} {n : I → Nat}

theorem Params.all (q : Params e u) (num : Count u n) (p : (i : I) → Fin (n i) → Bool)
    (test : ∀ {J : Type} {a : Source J} {z : Env J} (g : J → I)
      (j : (x : J) → Fin (n (g x))), Link e a g → Params a z → Access u z g →
      Count z (fun i => (j i).val) → Flag a (fun i => p (g i) (j i))) :
    Flag e (fun i => (List.finRange (n i)).all (p i)) := by
  let check := fun i t => decide (∀ j : Fin (n i), j.val < t → p i j = true)
  have done : Flag e (fun i => check i (n i)) := by
    refine (q.counter num).iterate (fun i t => [check i t]) ?_
      ⟨_,Fits.const 1,fun _ _ _ => le_rfl⟩ ?_
    · exact (Produces.const e [true]).congr fun _ => by simp [check]
    intro J d g t link idx lt prev
    obtain ⟨v,a,l,pos⟩ := (q.pull link).more idx
    let k := fun i => (⟨t i,lt i⟩ : Fin (n (g i)))
    have h := test g k link a ((Access.map u g).trans l) pos
    refine (Flag.binary prev h (· && ·)).congr fun i => ?_
    simp only [List.cons.injEq,and_true,check]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨rest,last⟩ j le
      by_cases low : j.val < t i
      · exact rest j low
      · exact (show j = k i from Fin.ext (by simp only [k]; omega)) ▸ last
    · intro all
      exact ⟨fun j le => all j (by omega),all (k i) (Nat.lt_succ_self _)⟩
  refine done.congr fun i => ?_
  simp only [List.cons.injEq,and_true]
  apply Bool.eq_iff_iff.mpr
  simp [check,List.all_eq_true]

end Uxn.ZK.Proof.Stream

import ZKVM.Proof.DrawMachine.Intervals

/-! A polynomial number of streams may have different lengths. Their
common bound follows from the running time of the uniform generator. -/
namespace Uxn.ZK.Proof.Stream
open Compiler Compute

private theorem length_sum {v : List Bits} {k : Nat} (le : ∀ x ∈ v, x.length ≤ k) :
    v.flatten.length ≤ v.length*k := by
  induction v with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatten_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih (fun _ h => le _ (.tail _ h))) (le _ (.head _))

variable {I : Type} {e : Source I} {n : I → Nat}

theorem Produces.gather (num : Counter e n) (v : (i : I) → Fin (n i) → Bits)
    (each : ∀ {J : Type} {a : Source J} (f : J → I) (j : (x : J) → Fin (n (f x))),
      Link e a f → Counter a (fun x => (j x).val) → Produces a (fun x => v (f x) (j x))) :
    Produces e (fun i => (List.finRange (n i)).flatMap (v i)) := by
  let state := fun i t => ((List.ofFn (v i)).take t).flatten
  let a := fun j : Row n => j.1
  have small : Poly (fun j => e.scale (a j)) (fun j => j.2.val) :=
    (num.poly.map a).mono (fun j => j.2.isLt.le)
  have len : Fits (e.toClock.map a) (fun j => (Compiler.pair (unary j.2.val) (e.data (a j))).length) := by
    simp only [pair_length,unary_length]
    exact (Fits.small (((Poly.const 2).mul small).add (Poly.const 1))).add (e.fits.map a)
  let d : Source (Row n) := ⟨_,_,len⟩
  have both : Produces d (fun j => Compiler.pair (unary j.2.val) (e.data (a j))) := Produces.data _
  have link : Link e d a := ⟨both.second,Poly.base,Fits.span _⟩
  obtain ⟨k,bound⟩ := (each a Sigma.snd link ⟨small,both.first⟩).fits.degree
  have size : Bounded e.toClock n state := by
    refine ⟨_,Fits.left num.poly ((Fits.span e.toClock).mul (Poly.power k)),?_⟩
    intro i t le
    apply (length_sum (k := e.span i*(e.scale i+2)^k) ?_).trans
    · exact Nat.mul_le_mul_right _ ((List.length_take_le ..).trans le)
    intro x mem
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_take mem)
    exact bound ⟨i,j⟩
  have all : Produces e (fun i => state i (n i)) := by
    refine num.iterate state (const _ []) size ?_
    intro J a f t link idx lt prev
    refine (prev.append (each f (fun j => ⟨t j,lt j⟩) link idx)).congr fun i => ?_
    have hi : t i < (List.ofFn (v (f i))).length := by simp [lt]
    simp [state,List.take_succ_eq_append_getElem hi]
  exact all.congr fun i => by
    unfold state
    rw [List.take_of_length_le (by simp),List.ofFn_eq_map,List.flatMap_def]

end Uxn.ZK.Proof.Stream

namespace Uxn.ZK.Proof.Compute
open Uxn.ZK.Proof.Stream

theorem gather {I : Type} {u : Env I} {n : I → Nat} (num : Count u n) (v : (i : I) → Fin (n i) → Bits)
    (each : ∀ {J : Type} {z : Env J} (f : J → I) (j : (x : J) → Fin (n (f x))),
      Access u z f → Count z (fun x => (j x).val) → Computes z (fun x => v (f x) (j x))) :
    Computes u (fun i => (List.finRange (n i)).flatMap (v i)) := by
  refine Stream.Produces.local (Stream.Produces.gather ((single_params u).counter num) v ?_)
  intro J a f j link idx
  obtain ⟨y,sub,access,pos⟩ := ((single_params u).pull link).extend idx.read (by simpa using idx.poly)
  exact sub.get (each f j ((Access.map u f).trans access) pos)

end Uxn.ZK.Proof.Compute

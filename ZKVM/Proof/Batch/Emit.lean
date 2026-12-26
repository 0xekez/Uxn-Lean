import ZKVM.Proof.Batch.Parameters

/-!
A list of mathematical objects is stored as its encoded records.
Access to the mathematical object in a local proof does not grant
access to any of its fields other than the supplied bits.
-/
namespace Uxn.ZK.Proof.Stream
open Compiler Compute

variable {I : Type} {e : Source I} {u : Env I} {A : I → Type}
  {xs : (i : I) → List (A i)} {f g : (i : I) → A i → Bits}

def pack {α : Type} (xs : List α) (f : α → Bits) := xs.flatMap (fun x => frame (f x))

def Narrow (c : Clock I) (xs : (i : I) → List (A i)) (f : (i : I) → A i → Bits) :=
  ∃ t, Poly c.scale t ∧ ∀ i, ∀ x ∈ xs i, (f i x).length ≤ t i

theorem length_le_pack {α : Type} (x : List α) (f : α → Bits) :
    x.length ≤ (pack x f).length := by
  induction x with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    change (x::xs).length ≤ (frame (f x) ++ pack xs f).length
    rw [List.length_cons,List.length_append,frame_length]
    omega

theorem Produces.rows (h : Produces e (fun i => pack (xs i) (f i))) :
    Fits e.toClock (fun i => (xs i).length) := h.fits.mono fun _ => length_le_pack ..

theorem Produces.emit (params : Params e u)
    (h : Produces e (fun i => pack (xs i) (f i))) (size : Narrow e.toClock xs f)
    (step : ∀ {J : Type} {d : Env J} (a : J → I) (x : (j : J) → A (a j)),
      Access u d a → (∀ j, x j ∈ xs (a j)) → Computes d (fun j => f (a j) (x j)) →
      Computes d (fun j => g (a j) (x j))) :
    Produces e (fun i => (xs i).flatMap (g i)) := by
  let row := fun i j => f i ((xs i).get j)
  let out := fun i j => g i ((xs i).get j)
  have small : PerRow e.toClock (fun i => (xs i).length) (fun i j => (row i j).length) := by
    obtain ⟨t,p,le⟩ := size
    exact (p.map Sigma.fst).mono fun _ => le _ _ (List.get_mem ..)
  have input : Produces e (fun i => records (List.ofFn (row i))) := by
    refine h.congr fun i => ?_
    rw [show row i = f i ∘ (xs i).get from rfl,← List.map_ofFn,List.ofFn_get]
    simp only [pack,records,List.flatMap_map]
  have run : Produces e (fun i => Compiler.pair (blocks (out i)) []) := by
    refine pass (s := fun _ _ => []) params.data params.scale (const e []) input h.rows
      ⟨_,Poly.const 0,fun _ _ _ => le_rfl⟩ small ?_
    intro J d a j access _ data
    exact (step a (fun t => (xs (a t)).get (j t)) access
      (fun _ => List.get_mem ..) data).pair (Computes.const _ [])
  refine run.first.congr fun i => ?_
  rw [blocks,show out i = g i ∘ (xs i).get from rfl,← List.map_ofFn,List.ofFn_get,
    List.flatMap_def]

theorem Produces.transform (params : Params e u)
    (h : Produces e (fun i => pack (xs i) (f i))) (size : Narrow e.toClock xs f)
    (step : ∀ {J : Type} {d : Env J} (a : J → I) (x : (j : J) → A (a j)),
      Access u d a → (∀ j, x j ∈ xs (a j)) → Computes d (fun j => f (a j) (x j)) →
      Computes d (fun j => g (a j) (x j))) :
    Produces e (fun i => pack (xs i) (g i)) :=
  emit (g := fun i x => frame (g i x)) params h size
    (fun a x access mem data => framed (step a x access mem data))

end Uxn.ZK.Proof.Stream

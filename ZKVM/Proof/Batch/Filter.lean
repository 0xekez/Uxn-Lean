import ZKVM.Proof.Batch.Radix

/-! Filter encoded records in a single pass, preserving equal-key order. -/
namespace Uxn.ZK.Proof.Stream
open Compiler Compute

private theorem selected {α : Type} (xs : List α) (f : α → Bits) (p : α → Bool) :
    xs.flatMap (fun x => if p x then frame (f x) else []) = pack (xs.filter p) f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,ih]
    cases h : p x <;> simp [pack,h]

theorem Produces.filter {I : Type} {e : Source I} {u : Env I} {A : I → Type}
    {xs : (i : I) → List (A i)} {f : (i : I) → A i → Bits} {p : (i : I) → A i → Bool}
    (params : Params e u) (h : Produces e (fun i => pack (xs i) (f i)))
    (size : Narrow e.toClock xs f)
    (test : ∀ {J : Type} {d : Env J} (a : J → I) (x : (j : J) → A (a j)),
      Access u d a → (∀ j, x j ∈ xs (a j)) → Computes d (fun j => f (a j) (x j)) →
      Bit d (fun j => p (a j) (x j))) :
    Produces e (fun i => pack ((xs i).filter (p i)) (f i)) := by
  refine (emit (g := fun i x => if p i x then frame (f i x) else []) params h size
    ?_).congr (fun _ => selected ..)
  intro J d a x access mem data
  exact (test a x access mem data).ite (framed data) (Computes.const d [])

end Uxn.ZK.Proof.Stream

namespace Uxn.ZK.Proof.Batch
open Compiler Uxn.ZK.Proof.Stream Compute Proximity

def record {d : Nat} (v : VectorBits d → Bits) (x : VectorBits d) :=
  pair (List.ofFn x) (v x)

variable {I : Type} {e : Source I} {d : I → Nat} {v : (i : I) → VectorBits (d i) → Bits}
    {xs : (i : I) → List (VectorBits (d i))}

theorem sift {t : I → Nat} (idx : Counter e t) (lt : ∀ i, t i < d i)
    (h : Stream.Produces e (fun i => pack (xs i) (record (v i))))
    (size : Narrow e.toClock xs (fun i => record (v i))) :
    Stream.Produces e (fun i => pack (partition (t i) (xs i)) (record (v i))) := by
  obtain ⟨u,params,k⟩ := idx.params
  have test {J : Type} {a : Env J} (f : J → I) (x : (j : J) → VectorBits (d (f j)))
      (access : Access u a f) (data : Computes a (fun j => record (v (f j)) (x j))) :
      Bit a (fun j => bit (t (f j)) (x j)) := by
    refine (Computes.lookup (v := x) data.first (fun j => ⟨_,lt (f j)⟩)
      (k.pull access)).congr fun j => ?_
    have eq := congrFun (Routing.bits_number (x j)) ⟨_,lt (f j)⟩
    exact congrArg (fun b => [b]) eq.symm
  have left := Produces.filter (p := fun i x => !bit (t i) x) params h size
    (fun f x access _ data => (test f x access data).unary (!·))
  have right := Produces.filter (p := fun i => bit (t i)) params h size
    (fun f x access _ data => test f x access data)
  exact (left.append right).congr fun _ => (List.flatMap_append ..).symm

end Uxn.ZK.Proof.Batch

import ZKVM.Proof.Batch.Shift

/-! Repeat a transformation of a whole table, accounting for every stored address. -/
namespace Uxn.ZK.Proof.Batch
open Compiler Compute Uxn.ZK.Proof.Stream Proximity

theorem encode_size {d t : Nat} {v : VectorBits d → Bits} (le : ∀ x, (v x).length ≤ t) :
    (encode v).length ≤ 2^d * (2*(2*d+1+t)+1) := by
  suffices ∀ xs : List (VectorBits d),
      (pack xs (record v)).length ≤ xs.length * (2*(2*d+1+t)+1) by
    simpa [encode] using this (order d)
  intro xs
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    change (frame (record v x) ++ pack xs (record v)).length ≤ _
    rw [List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm _ (2*_+1)]
    apply Nat.add_le_add _ ih
    rw [frame_length,record,pair_length,List.length_ofFn]
    have h := le x
    omega

variable {I : Type} {e : Source I} {d n : I → Nat}

theorem Table.iterate (num : Counter e n) (v : (i : I) → Nat → VectorBits (d i) → Bits)
    (start : Table e (fun i => v i 0))
    (size : ∃ p, Poly e.scale p ∧ ∀ i t, t ≤ n i → ∀ x, (v i t x).length ≤ p i)
    (step : ∀ {J : Type} {a : Source J} (f : J → I) (t : J → Nat), Link e a f →
      Counter a t → (∀ j, t j < n (f j)) → Table a (fun j => v (f j) (t j)) →
      Table a (fun j => v (f j) (t j+1))) :
    Table e (fun i => v i (n i)) := by
  obtain ⟨p,h,le⟩ := size
  refine ⟨start.dim,⟨p,h,fun i => le i _ le_rfl⟩,?_⟩
  have space : Bounded e.toClock n (fun i t => encode (v i t)) := by
    have row := (((Poly.const 2).mul start.dim.poly).add (Poly.const 1)).add h
    exact ⟨_,start.rows.mul (((Poly.const 2).mul row).add (Poly.const 1)),
      fun i j ok => encode_size (le i j ok)⟩
  refine num.iterate _ start.data space ?_
  intro J a f t link idx lt data
  have small : Compact a.toClock (fun j => v (f j) (t j)) :=
    ⟨_,h.comp f link.scale,fun j => le _ _ (lt j).le⟩
  exact (step f t link idx lt ⟨start.dim.pull link,small,data⟩).data

end Uxn.ZK.Proof.Batch

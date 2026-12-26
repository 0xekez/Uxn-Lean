import ZKVM.Proof.Arithmetic.Double
import ZKVM.Proof.Arithmetic.Height
import ZKVM.Proof.Proximity.System

/-!
The whole tower is uniform. Its base description is fixed, and
every later description is built by the same doubling procedure.
-/
namespace Uxn.ZK.Proof.Arithmetic
open Proximity Compute
variable {I : Type} {e : Env I} {l n b h : I → Nat}

theorem tower (height : Count e l) (width : Poly e.scale (fun i => 2^l i)) :
    Ready e (fun i => Binary.tower (l i)) := by
  refine height.iterate (fun _ t => description (Binary.tower t))
    (Computes.const e (description Binary.base)) ?_ ?_
  · let s (w : Nat) := 2*w+1+(2*w+1+w*(w*w))
    refine ⟨fun i => s (2^l i),?_,?_⟩
    · unfold s
      with_reducible
        repeat' first | assumption | apply Poly.const | apply Poly.add | apply Poly.mul
    · intro i t le
      have p := Nat.pow_le_pow_right (by decide : 0 < 2) le
      have q := Nat.add_le_add_right (Nat.mul_le_mul_left 2 p) 1
      rw [size,Binary.tower_width]
      exact Nat.add_le_add q (Nat.add_le_add q (Nat.mul_le_mul p (Nat.mul_le_mul p p)))
  intro J d a t _ _ _ acc
  exact (show Ready d (fun j => Binary.tower (t j)) from acc).double

open Binary.Packed in
theorem packed_description {f : Binary} {a : Ops f.width} (ok : Correct f a) :
    description (binary ok) = description f := by
  have write (x : BitVec f.width) : (binary ok).write x = f.write (decode f x) := by
    change List.ofFn ((bits f.width).symm x) = _
    rw [Binary.write,decode,Equiv.trans_apply,Equiv.symm_apply_apply]
  have matrix_eq : matrix (binary ok) = matrix f := by
    apply congrArg (@blocks f.width)
    funext i
    apply congrArg (@blocks f.width)
    funext j
    change (binary ok).write (a.mul (bits _ _) (bits _ _)) = _
    rw [write,ok.mul]
    simp only [decode,Equiv.trans_apply]
    erw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rfl
  unfold description
  rw [matrix_eq]
  change Compiler.pair ((binary ok).write ((decode f).symm 1))
    (Compiler.pair ((binary ok).write ((decode f).symm f.delta)) _) = _
  rw [write,write,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

theorem fitting (count : Count e n) :
    Ready e (fun i => Binary.fitting (n i)) := by
  unfold Ready Binary.fitting
  simp only [packed_description]
  apply tower count.pred.log2.succ
  refine ((Poly.const 2).mul count.succ.bound).mono ?_
  intro i
  rw [Nat.pow_succ']
  apply Nat.mul_le_mul_left
  by_cases h : n i - 1 = 0
  · simp [h]
  · exact (Nat.log2_self_le h).trans (by omega)

theorem field (pn : Count e n) (pb : Count e b) (ph : Count e h) :
    Ready e (fun i => Proximity.field (n i) (b i) (h i)) :=
  fitting ((pn.add (((Count.const e 2).mul pn).add pb.succ)).max
    (ph.add (pb.add (Count.const e 3))).succ)

end Uxn.ZK.Proof.Arithmetic

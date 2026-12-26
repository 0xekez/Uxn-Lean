import ZKVM.Proof.Proximity.Bits
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Multiplication is bilinear in the bit coordinates. A width-w
field needs only the w by w matrix of products of unit vectors.
-/
namespace Uxn.ZK.Proof.Arithmetic
open Proximity Finset
variable (f : Binary)

theorem zero_bits : f.encode.symm 0 = fun _ => false := by
  let x : VectorBits f.width := fun _ => false
  have zero : f.encode x = 0 := by
    rw [← f.cancel (f.encode x),← f.additive]
    rfl
  rw [← zero,Equiv.symm_apply_apply]

theorem add_bits (x y : f.K) :
    f.encode.symm (x+y) = xorBits (f.encode.symm x) (f.encode.symm y) := by
  apply f.encode.injective
  rw [Equiv.apply_symm_apply,f.additive,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

def unit (i : Fin f.width) : f.K := f.encode (fun j => decide (i.val = j.val))

theorem expand (x : f.K) :
    (∑ i, if f.encode.symm x i then unit f i else 0) = x := by
  have part (s : Finset (Fin f.width)) (j : Fin f.width) :
      f.encode.symm (∑ i ∈ s, if f.encode.symm x i then unit f i else 0) j =
        if j ∈ s then f.encode.symm x j else false := by
    induction s using Finset.induction_on with
    | empty => simp [zero_bits]
    | @insert i s outside ih =>
      rw [sum_insert outside,add_bits,xorBits,ih]
      by_cases hit : i = j
      · subst i
        cases f.encode.symm x j <;> simp [outside,unit,zero_bits]
      · have ne : i.val ≠ j.val := fun h => hit (Fin.ext h)
        cases f.encode.symm x i <;> simp [Ne.symm hit,ne,unit,zero_bits]
  apply f.encode.symm.injective
  funext j
  simpa using part univ j

theorem product (x y : f.K) :
    x*y = ∑ i, ∑ j, if f.encode.symm x i && f.encode.symm y j then
        unit f i * unit f j else 0 := by
  calc
    x*y = (∑ i, if f.encode.symm x i then unit f i else 0) *
        (∑ j, if f.encode.symm y j then unit f j else 0) := by rw [expand,expand]
    _ = _ := by
      rw [sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      cases f.encode.symm x i <;> cases f.encode.symm y j <;> simp

end Uxn.ZK.Proof.Arithmetic

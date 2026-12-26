import ZKVM.Proof.Universal.Cpu.PageMachine

/-! Read one 227-bit record per aligned page. Expanding to its sixteen
rows duplicates records by four address bits, independently of the
number of pages. -/
namespace Uxn.ZK.Proof.Universal.Cpu.PageUnit
open Compute Uxn.ZK.Proof.Stream Geometry Proximity AdjacentAir.Slots

variable {n : Nat}

theorem page_count (height : 4 ≤ n) : 2^n/16 = 2^(n-4) := by
  conv_lhs => rw [show n = n-4+4 by omega,Nat.pow_add]
  exact Nat.mul_div_cancel _ (by decide)

def pageIndex (height : 4 ≤ n) (x : VectorBits (n-4)) : Page n :=
  Fin.cast (page_count height).symm (Adjacent.index x)

def merge (height : 4 ≤ n) : VectorBits (n-4) × VectorBits 4 ≃ VectorBits n :=
  (Equiv.prodComm _ _).trans (Batch.glue (show n = 4+(n-4) by omega))

theorem merge_bits (height : 4 ≤ n) (x : VectorBits (n-4)) (s : VectorBits 4) :
    List.ofFn (merge height (x,s)) = List.ofFn s ++ List.ofFn x :=
  Batch.glue_bits _ _ _

theorem merge_page (height : 4 ≤ n) (x : VectorBits (n-4)) (s : VectorBits 4) :
    page height (Adjacent.index (merge height (x,s))) = pageIndex height x := by
  apply Fin.ext
  let t := Adjacent.index (h := n) (merge height (x,s))
  change t.val / 2^4 = (Adjacent.index (h := n-4) x).val
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < n-4
  · rw [← Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight]
    have ht : 4+i < n := by omega
    change Adjacent.row n t ⟨4+i,ht⟩ =
      Adjacent.row (n-4) (Adjacent.index x) ⟨i,inside⟩
    exact (congrFun (Adjacent.row_index (h := n) (merge height (x,s))) ⟨4+i,ht⟩).trans
      ((Batch.glue_right (show n = 4+(n-4) by omega) s x ⟨i,inside⟩ ht).trans
        (congrFun (Adjacent.row_index (h := n-4) x) ⟨i,inside⟩).symm)
  · have lo : t.val / 2^4 < 2^(n-4) := by
      rw [← page_count height]
      exact (page height t).isLt
    have hi : 2^(n-4) ≤ 2^i := Nat.pow_le_pow_right (by decide) (le_of_not_gt inside)
    rw [Nat.testBit_lt_two_pow (lo.trans_le hi),
      Nat.testBit_lt_two_pow ((Adjacent.index (h := n-4) x).isLt.trans_le hi)]

end Uxn.ZK.Proof.Universal.Cpu.PageUnit

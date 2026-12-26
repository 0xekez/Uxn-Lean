import ZKVM.Proof.OracleMachine.Scan

/-! Low-bit-first traversal visits the leaves in bit-reversed order. -/
namespace Uxn.ZK.Proof.Traversal
open RO.Merkle Batch Proximity
variable {h : Nat}

def flipIndex (h : Nat) : Equiv.Perm (Index h) where
  toFun x j := x j.rev
  invFun x j := x j.rev
  left_inv x := by funext j; simp
  right_inv x := by funext j; simp

theorem reversed (x : Index h) :
    List.ofFn (flipIndex h x) = (List.ofFn x).reverse := by
  apply List.ext_getElem
  · simp
  intro i a b
  simp [List.getElem_reverse,flipIndex,Fin.rev]
  congr 1
  ext
  dsimp
  omega

def leaves (h : Nat) := (order h).map (flipIndex h)

private theorem high (i : Fin (2^h)) (b : Bool) :
    flipIndex (h+1) (Routing.bits (h+1) (2^h*b.toNat+i.val)) =
      Cube.push b (flipIndex h (Routing.bits h i.val)) := by
  have pos : 0 < 2^h := by positivity
  funext j
  cases j using Fin.cases with
  | zero =>
    change (2^h*b.toNat+i.val).testBit (Fin.rev (0 : Fin (h+1))).val = b
    rw [Fin.rev_zero,Fin.val_last,Nat.testBit_eq_decide_div_mod_eq,Nat.mul_add_div pos,
      Nat.div_eq_of_lt i.isLt,Nat.add_zero]
    cases b <;> rfl
  | succ k =>
    simp only [flipIndex,Equiv.coe_fn_mk,Cube.push,Fin.cons_succ,Routing.bits,
      Fin.rev_succ,Fin.val_castSucc]
    have eq := Nat.testBit_mod_two_pow (2^h*b.toNat+i.val) h k.rev.val
    rw [Nat.mul_comm,Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt i.isLt,
      decide_eq_true k.rev.isLt,Bool.true_and] at eq
    simpa only [Nat.add_comm,Nat.mul_comm] using eq.symm

theorem children (h : Nat) :
    leaves (h+1) = (leaves h).map (Cube.push false) ++ (leaves h).map (Cube.push true) := by
  simp only [leaves,order,List.map_ofFn,Function.comp_def]
  rw [List.ofFn_congr (show 2^(h+1) = 2^h+2^h by rw [Nat.pow_succ,Nat.mul_two]),
    List.ofFn_add]
  congr 1
  · apply congrArg List.ofFn
    funext j
    simpa using high j false
  · apply congrArg List.ofFn
    funext j
    simpa [Nat.add_comm] using high j true

end Uxn.ZK.Proof.Traversal

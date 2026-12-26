import ZKVM.Proof.Additive.Entropy

/-! The least significant bit comes first. Reading a vector as a number
and extracting that many low bits gives the original vector. -/
namespace Uxn.ZK.Proof.Routing
open Proximity Additive.Entropy

variable {d : Nat}

def bits (d x : Nat) : VectorBits d := fun i => x.testBit i.val

theorem bits_number (i : VectorBits d) : bits d (number i) = i := by
  induction d with
  | zero => exact Subsingleton.elim _ _
  | succ d ih =>
    funext k
    cases k using Fin.cases with
    | zero =>
      rw [bits,Fin.val_zero,number,Nat.testBit_zero]
      cases i 0 <;> simp [Bool.toNat]
    | succ j =>
      let y := Fin.tail (α := fun _ => Bool) i
      have step : number i / 2 = number y := by
        rw [number]
        unfold y
        cases i 0 <;> simp [Bool.toNat]
        omega
      rw [bits,Fin.val_succ,Nat.testBit_succ,step]
      exact congrFun (ih y) j

theorem number_bits {x : Nat} (small : x < 2^d) : number (bits d x) = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases le : i < d
  · exact congrFun (bits_number (bits d x)) ⟨i,le⟩
  · have zero (a : Nat) (lt : a < 2^d) : a.testBit i = false := by
      have eq := Nat.testBit_mod_two_pow a d i
      simpa [Nat.mod_eq_of_lt lt,le] using eq
    exact (zero _ (number_lt _)).trans (zero _ small).symm

def equiv (d : Nat) : VectorBits d ≃ Fin (2^d) where
  toFun i := ⟨_,number_lt i⟩
  invFun x := bits d x.val
  left_inv := bits_number
  right_inv x := Fin.ext (number_bits x.isLt)

end Uxn.ZK.Proof.Routing

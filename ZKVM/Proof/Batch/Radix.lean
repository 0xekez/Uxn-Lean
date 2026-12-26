import ZKVM.Proof.Batch.Order

/-! Stable partitioning by one more bit orders the low bits of every address. -/
namespace Uxn.ZK.Proof.Batch
open Proximity Additive.Entropy
variable {d : Nat}

def bit (r : Nat) (x : VectorBits d) := (number x).testBit r

def partition (r : Nat) (xs : List (VectorBits d)) :=
  xs.filter (fun x => !bit r x) ++ xs.filter (bit r)

def sort (xs : List (VectorBits d)) : Nat → List (VectorBits d)
  | 0 => xs
  | t+1 => partition t (sort xs t)

theorem preserves (xs : List (VectorBits d)) (t : Nat) : (sort xs t).Perm xs := by
  induction t with
  | zero => exact List.Perm.refl _
  | succ t ih =>
    have eq := List.filter_append_perm (fun x : VectorBits d => !bit t x) (sort xs t)
    simp only [Bool.not_not] at eq
    exact eq.trans ih

private theorem digit (r : Nat) (x : VectorBits d) :
    number x % 2^(r+1) = number x % 2^r + if bit r x then 2^r else 0 := by
  rw [Nat.pow_succ,Nat.mod_mul,bit,Nat.testBit_eq_decide_div_mod_eq]
  simp only [decide_eq_true_eq]
  split
  · next h => rw [h,Nat.mul_one]
  · next h =>
    rw [show number x / 2^r % 2 = 0 by omega,Nat.mul_zero]

theorem low (xs : List (VectorBits d)) (r : Nat) :
    (sort xs r).Pairwise (fun x y => number x % 2^r ≤ number y % 2^r) := by
  induction r with
  | zero =>
    simp only [pow_zero,Nat.mod_one]
    exact List.pairwise_of_forall (fun _ _ => le_rfl)
  | succ r ih =>
    have same (p : VectorBits d → Bool) (b : Bool) (ok : ∀ x, p x = true → bit r x = b) :
        ((sort xs r).filter p).Pairwise
          (fun x y => number x % 2^(r+1) ≤ number y % 2^(r+1)) := by
      apply (ih.filter p).imp_of_mem
      intro x y hx hy le
      rw [digit,digit,ok x (List.mem_filter.mp hx).2,ok y (List.mem_filter.mp hy).2]
      exact Nat.add_le_add_right le _
    rw [sort,partition,List.pairwise_append]
    refine ⟨same _ false (by simp),same _ true (by simp),?_⟩
    intro x hx y hy
    have a := (List.mem_filter.mp hx).2
    have b := (List.mem_filter.mp hy).2
    simp only [Bool.not_eq_true'] at a
    rw [digit,digit,a,b,if_pos rfl,if_neg (by decide)]
    have := Nat.mod_lt (number x) (Nat.two_pow_pos r)
    omega

theorem canonical {xs : List (VectorBits d)} (ok : xs.Perm (order d)) :
    sort xs d = order d := by
  have sorted : (sort xs d).Pairwise (fun x y => number x ≤ number y) := by
    refine (low xs d).imp ?_
    intro x y
    rw [Nat.mod_eq_of_lt (number_lt x),Nat.mod_eq_of_lt (number_lt y)]
    exact id
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ a b => number_injective (le_antisymm a b))
    sorted (ordered d) ((preserves xs d).trans ok)

end Uxn.ZK.Proof.Batch

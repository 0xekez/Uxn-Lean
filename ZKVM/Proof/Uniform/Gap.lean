import ZKVM.Proof.Uniform.Rare

/-!
Keep the two directions of the integer advantage bound explicit
until all independent tapes have been summed out.
-/
namespace Uxn.ZK.Proof.Uniform
open Finset

def Gap (n fee x y : Nat) :=
  x * 2^n ≤ y * 2^n + fee ∧ y * 2^n ≤ x * 2^n + fee

namespace Gap
variable {n c d x y z w : Nat}

theorem same (n c x : Nat) : Gap n c x x := ⟨Nat.le_add_right ..,Nat.le_add_right ..⟩

theorem weaken (h : Gap n c x y) (le : c ≤ d) : Gap n d x y :=
  ⟨h.1.trans (Nat.add_le_add_left le _),h.2.trans (Nat.add_le_add_left le _)⟩

theorem add (a : Gap n c x y) (b : Gap n d z w) : Gap n (c+d) (x+z) (y+w) := by
  unfold Gap at *
  rw [Nat.add_mul,Nat.add_mul]
  omega

theorem sum {I : Type} (s : Finset I) {f g : I → Nat}
    (bound : ∀ i ∈ s, Gap n c (f i) (g i)) :
    Gap n (s.card * c) (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact same ..
  | @insert a s fresh ih =>
    rw [sum_insert fresh,sum_insert fresh,card_insert_of_notMem fresh,Nat.succ_mul,Nat.add_comm _ c]
    exact (bound a (mem_insert_self ..)).add (ih fun i hi => bound _ (mem_insert_of_mem hi))

theorem abs (h : Gap n c x y) : Int.natAbs (x - y) * 2^n ≤ c := by
  unfold Gap at h
  rcases le_total x y with le|le
  · rw [show Int.natAbs (x-y) = y-x by omega,Nat.sub_mul]
    omega
  · rw [show Int.natAbs (x-y) = x-y by omega,Nat.sub_mul]
    omega

theorem permute {X : Type} [Fintype X] (f g : X → Bool) (π : Equiv.Perm X)
    (bound : Rare n c fun x => f x ≠ g (π x)) :
    Gap n (Fintype.card X * c) (∑ x, (f x).toNat) (∑ x, (g x).toNat) := by
  let fee := fun x => flag (f x ≠ g (π x))
  have point (x : X) :
      (f x).toNat ≤ (g (π x)).toNat + fee x ∧ (g (π x)).toNat ≤ (f x).toNat + fee x := by
    cases a : f x <;> cases b : g (π x) <;> simp [fee,flag,a,b]
  have a := sum_le_sum (s := univ) (fun x _ => (point x).1)
  have b := sum_le_sum (s := univ) (fun x _ => (point x).2)
  have eq := Equiv.sum_comp π (fun x => (g x).toNat)
  rw [sum_add_distrib,eq] at a b
  constructor
  · apply le_trans (Nat.mul_le_mul_right _ a)
    rw [Nat.add_mul]
    exact Nat.add_le_add_left bound _
  · apply le_trans (Nat.mul_le_mul_right _ b)
    rw [Nat.add_mul]
    exact Nat.add_le_add_left bound _

end Gap
end Uxn.ZK.Proof.Uniform

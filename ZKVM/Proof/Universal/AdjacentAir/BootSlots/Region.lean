import ZKVM.Proof.Universal.AdjacentAir.Padding
import ZKVM.Proof.Universal.AdjacentAir

/-! A single polynomial marks the final 16 times the public step
budget rows. Reverse the row's coordinates for the prefix selector.
The private execution length is irrelevant. -/
namespace Uxn.ZK.Proof.Universal.AdjacentAir.BootSlots
open Proximity Geometry Adjacent Constraint Polynomial
variable {c h : Nat} {x : PublicInput}

private def highBasis (c h : Nat) : Cube (FieldAt c h) h where
  point a := (subspace c 0 (h+1)).point (a ∘ Fin.rev)
  inj := by
    intro a b eq
    funext j
    have same : a ∘ Fin.rev = b ∘ Fin.rev := (subspace c 0 (h+1)).inj eq
    simpa using congrFun same j.rev
  add a b := (subspace c 0 (h+1)).add (a ∘ Fin.rev) (b ∘ Fin.rev)

def suffix (c h : Nat) (x : PublicInput) : Scalar c h → Scalar c h :=
  prefixValue (highBasis c h) (outside c 0 (h+1)) (h-(x.logSteps+4)) (fun _ => true)

theorem suffix_poly (c h : Nat) (x : PublicInput) :
    ∃ p : (Scalar c h)[X], p.natDegree < 2^h ∧ ∀ t, suffix c h x t = p.eval t :=
  prefix_poly ..

theorem high (d : Nat) (n : Fin (2^h)) :
    Match (h-d) (fun _ => true) (row h n ∘ Fin.rev) ↔ 2^h-2^d ≤ n.val := by
  change Match (h-d) (fun _ => true) ((fun j : Fin h => n.val.testBit j.val) ∘ Fin.rev) ↔ _
  constructor
  · intro yes
    suffices lt : 2^h-(n.val+1) < 2^d by omega
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    rw [Nat.testBit_two_pow_sub_succ n.isLt]
    by_cases small : i < h
    · let j := (⟨i,small⟩ : Fin h)
      have eq := yes j.rev (by simp [Fin.val_rev,j]; omega)
      have one : n.val.testBit i = true := by simpa [j] using eq
      simp [one]
    · simp [small]
  · intro bound i hi
    have small : 2^h-(n.val+1) < 2^d := by omega
    have level : d ≤ i.rev.val := by rw [Fin.val_rev]; omega
    have eq := Nat.testBit_lt_two_pow (small.trans_le (Nat.pow_le_pow_right (by decide) level))
    rw [Nat.testBit_two_pow_sub_succ n.isLt,decide_eq_true i.rev.isLt,Bool.true_and] at eq
    simpa using eq

theorem suffix_point (c : Nat) (x : PublicInput) (n : Fin (2^h)) :
    suffix c h x (point c h n) = if Padding.base x h ≤ n.val then 1 else 0 := by
  have pt : point c h n =
      (highBasis c h).point (row h n ∘ Fin.rev) + outside c 0 (h+1) := by
    change (subspace c 0 (h+1)).point (row h n) + _ =
      (subspace c 0 (h+1)).point (row h n ∘ Fin.rev ∘ Fin.rev) + _
    simp [Function.comp_def]
  have eq : Padding.base x h = 2^h-2^(x.logSteps+4) := by
    rw [Padding.base,PublicInput.steps,Nat.pow_add,Nat.mul_comm (2^x.logSteps)]
  rw [suffix,pt,prefix_point,eq]
  split
  · next yes => rw [if_pos ((high _ n).mp yes)]
  · next no => rw [if_neg (mt (high _ n).mpr no)]

theorem boot_fits (height : bootClockBits x ≤ h) :
    (boot x).length ≤ Padding.base x h := by
  have := Padding.capacity height
  rw [boot_length,Padding.base]
  omega

end Uxn.ZK.Proof.Universal.AdjacentAir.BootSlots

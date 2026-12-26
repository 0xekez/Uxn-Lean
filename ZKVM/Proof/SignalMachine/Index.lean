import ZKVM.Proof.LayoutMachine.Append

/-! Advance a binary row index modulo its bit width. The unary
counter for the width stays polynomial even on an exponential grid. -/
namespace Uxn.ZK.Proof.Compute
open Routing

def digits (d n : Nat) := List.ofFn (bits d n)

@[simp] theorem digits_length (d n : Nat) : (digits d n).length = d := List.length_ofFn

theorem increment (n k : Nat) :
    (n+1).testBit k = xor (n.testBit k) (decide (∀ j : Fin k, n.testBit j.val = true)) := by
  induction k generalizing n with
  | zero =>
    by_cases h : n%2 = 1
    · simp [Nat.testBit_zero,h,show (n+1)%2 ≠ 1 by omega]
    · simp [Nat.testBit_zero,h,show (n+1)%2 = 1 by omega]
  | succ k ih =>
    simp only [Nat.testBit_succ,Fin.forall_fin_succ,Fin.val_zero,Fin.val_succ]
    by_cases h : n%2 = 1
    · simpa [Nat.testBit_zero,h,show (n+1)/2 = n/2+1 by omega] using ih (n/2)
    · simp [Nat.testBit_zero,h,show (n+1)/2 = n/2 by omega]

variable {I : Type} {u : Env I} {d n : I → Nat}

abbrev Digits (u : Env I) (d n : I → Nat) := Computes u (fun i => digits (d i) (n i))

theorem Digits.zero (num : Count u d) : Digits u d (fun _ => 0) := by
  refine ofFn num (fun i => bits (d i) 0) ?_
  intro J z g j _ _
  exact (Bit.const _ false).congr fun _ => by simp [bits]

theorem Digits.size (x : Digits u d n) : Count u d :=
  x.length.congr fun _ => by simp

theorem Digits.succ (x : Digits u d n) : Digits u d (fun i => n i+1) := by
  refine ofFn x.size (fun i => bits (d i) (n i+1)) ?_
  intro J z g j access idx
  have here := x.pull access
  have lower : Bit z (fun i => decide (∀ k : Fin (j i).val,
      (n (g i)).testBit k.val = true)) := by
    refine idx.all (fun i k => (n (g i)).testBit k.val) ?_
    intro K a l k keys pos
    exact (here.pull keys).lookup (fun t => ⟨(k t).val,(k t).isLt.trans (j (l t)).isLt⟩) pos
  exact ((here.lookup j idx).binary lower xor).congr
    fun i => congrArg (fun b => [b]) (increment _ _).symm

theorem Digits.low (x : Digits u (fun i => d i+1) n) (num : Count u d) :
    Digits u d n := by
  refine ofFn num (fun i => bits (d i) (n i)) ?_
  intro J z g j access idx
  exact (x.pull access).lookup (fun i => (j i).castSucc) idx

theorem Digits.below (x : Digits u (fun i => d i+1) n) (num : Count u d)
    (lt : ∀ i, n i < 2^(d i+1)) :
    Bit u (fun i => decide (n i < 2^d i)) := by
  have top := x.lookup (fun _ => Fin.last _) num
  refine (top.unary (!·)).congr fun i => ?_
  simp only [bits,Fin.val_last]
  by_cases h : n i < 2^d i
  · simp [Nat.testBit_lt_two_pow h,h]
  · simp [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (le_of_not_gt h) (lt i),h]

end Uxn.ZK.Proof.Compute

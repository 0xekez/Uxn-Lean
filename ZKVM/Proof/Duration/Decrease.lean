import ZKVM.Proof.FixedMachine.Annotation

/-! Saturating binary countdown on the verifier. No unary version
of the execution bound is needed for the comparison. -/
namespace Uxn.ZK.Proof.Compute
open Routing

theorem decrement (n k : Nat) :
    n.testBit k = xor ((n+1).testBit k)
      (decide (∀ j : Fin k, (n+1).testBit j.val = false)) := by
  induction k generalizing n with
  | zero =>
    by_cases h : n%2 = 1
    · simp [Nat.testBit_zero,h,show (n+1)%2 ≠ 1 by omega]
    · simp [Nat.testBit_zero,h,show (n+1)%2 = 1 by omega]
  | succ k ih =>
    simp only [Nat.testBit_succ,Fin.forall_fin_succ,Fin.val_zero,Fin.val_succ]
    by_cases h : n%2 = 1
    · simpa [Nat.testBit_zero,show (n+1)%2 ≠ 1 by omega,
        show (n+1)/2 = n/2+1 by omega] using ih (n/2)
    · simp [Nat.testBit_zero,show (n+1)%2 = 1 by omega,show (n+1)/2 = n/2 by omega]

variable {I : Type} {u : Env I} {d n l : I → Nat}

theorem Digits.pred (x : Digits u d n) (pos : ∀ i, 0 < n i) :
    Digits u d (fun i => n i-1) := by
  refine ofFn x.size (fun i => bits (d i) (n i-1)) ?_
  intro J z g j access idx
  have here := x.pull access
  have lower : Bit z (fun i => decide (∀ k : Fin (j i).val,
      (n (g i)).testBit k.val = false)) := by
    have check := idx.all (fun i k => !(n (g i)).testBit k.val) (by
      intro K a f k keys p
      have v := (here.pull keys).lookup
        (fun t => ⟨(k t).val,(k t).isLt.trans (j (f t)).isLt⟩) p
      exact v.unary (!·))
    exact check.congr fun _ => by simp
  refine ((here.lookup j idx).binary lower xor).congr fun i => ?_
  have eq := decrement (n (g i)-1) (j i).val
  rw [Nat.sub_add_cancel (pos _)] at eq
  exact congrArg (fun b => [b]) eq.symm

theorem Digits.isZero (x : Digits u d n) (small : ∀ i, n i < 2^d i) :
    Bit u (fun i => decide (n i = 0)) := by
  have test := x.equal (Digits.zero x.size)
  refine test.congr ?_
  intro i
  have iff : digits (d i) (n i) = digits (d i) 0 ↔ n i = 0 := by
    refine ⟨fun h => ?_,by intro e; rw [e]⟩
    have h := congrArg Additive.Entropy.number (List.ofFn_injective h)
    rwa [number_bits (small i),number_bits (Nat.two_pow_pos _)] at h
  simp only [List.cons.injEq,and_true]
  rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]
  exact iff

theorem Digits.power (size : Count u d) (bit : Count u l) :
    Digits u d (fun i => 2^l i) := by
  refine ofFn size (fun i => bits (d i) (2^l i)) ?_
  intro J z g j access pos
  exact (pos.eq (bit.pull access)).congr fun _ => by simp [bits,Nat.testBit_two_pow,eq_comm]

end Uxn.ZK.Proof.Compute

namespace Uxn.ZK.Proof.Sources
open Compiler Compute Uxn.ZK.Proof.Stream

theorem units {I : Type} {e : Source I} {t : I → Nat} (num : Stream.Produces e (fun i => unary (t i))) :
    Stream.Produces e (fun i => records (List.replicate (t i) [])) := by
  have h := (Parses.emit Unit (frame [])).flat.pull (fun k => List.replicate k ())
  have data : Stream.Produces e (fun i => Code.bits (t i)) :=
    num.append (Stream.Produces.const _ [false])
  refine (h.read (x := t) (data.congr (fun _ => by simp [Code.listBits]))).congr ?_
  intro i
  simp [records,List.flatMap_def,List.map_replicate]

end Uxn.ZK.Proof.Sources

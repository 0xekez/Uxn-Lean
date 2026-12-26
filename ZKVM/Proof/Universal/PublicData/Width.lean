import ZKVM.Proof.Universal.PublicData.Count

/-! Convert a short binary counter to a unary bit width. The zero
case follows Parameters.bits, hence uses one bit. -/
namespace Uxn.ZK.Proof.Universal.PublicData
open Compute Compiler

private theorem update (n j : Nat) :
    (n % 2^(j+1)).log2 = if n.testBit j then j else (n % 2^j).log2 := by
  have bit : (n % 2^(j+1)).testBit j = n.testBit j := by simp [Nat.testBit_mod_two_pow]
  rw [← bit]
  have small := Nat.mod_lt n (Nat.two_pow_pos (j+1))
  rcases lt_or_ge (n % 2^(j+1)) (2^j) with le|ge
  · rw [Nat.testBit_lt_two_pow le,if_neg (by decide : false ≠ true)]
    have eq := Nat.mod_mod_of_dvd n (Nat.pow_dvd_pow 2 (Nat.le_succ j))
    rw [Nat.mod_eq_of_lt le] at eq
    exact congrArg Nat.log2 eq
  · rw [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt ge small,if_pos rfl]
    exact (Nat.log2_eq_iff (by have := Nat.two_pow_pos j; omega)).mpr ⟨ge,small⟩

variable {I : Type} {u : Env I} {d n : I → Nat}

theorem width (x : Digits u d n) (fits : ∀ i, n i < 2^d i) :
    Count u (fun i => (n i).log2+1) := by
  let state := fun i t => unary ((n i % 2^t).log2+1)
  have len : Short u d state := by
    refine ⟨_,x.size.succ.bound,?_⟩
    intro i j le
    simp only [state,unary_length]
    by_cases h : n i % 2^j = 0
    · simp [h]
    exact Nat.succ_le_succ (((Nat.log2_lt h).mpr
      (Nat.mod_lt (n i) (Nat.two_pow_pos j))).le.trans le)
  have out : Computes u (fun i => state i (d i)) := by
    refine x.size.iterate state ((Count.const u 1).congr fun _ => by simp [state,Nat.mod_one]) len ?_
    intro J a f t k j le prev
    have flag := (x.pull k).lookup (fun i => ⟨t i,le i⟩) j
    refine (flag.ite j.succ prev).congr fun i => ?_
    simp only [Routing.bits,state,update (n (f i)) (t i)]
    split <;> rename_i h <;> simp [h]
  exact out.congr fun i => by simp [state,Nat.mod_eq_of_lt (fits i)]

theorem rounded (x : Digits u d n) (fits : ∀ i, n i < 2^d i) :
    Count u (fun i => Parameters.bits (n i)) := by
  have pred : Digits u d (fun i => n i-1) := by
    apply (x.isZero fits).cases
    · exact (x.on _).congr fun i => by simp [of_decide_eq_true i.property]
    · exact (Digits.pred (x.on _) (fun i => Nat.pos_of_ne_zero (of_decide_eq_false i.property)))
  exact width pred (fun i => (Nat.sub_le ..).trans_lt (fits i))

theorem binary (size : Count u d) (num : Count u n) : Digits u d n := by
  refine num.iterate (fun i t => digits (d i) t) (Digits.zero size)
    ⟨_,size.bound,fun _ _ _ => (digits_length ..).le⟩ ?_
  intro J a f t _ _ _ prev
  exact Digits.succ (d := fun i => d (f i)) (n := t) prev

theorem bits (num : Count u n) : Count u (fun i => Parameters.bits (n i)) :=
  rounded (binary num num) (fun _ => Nat.lt_two_pow_self)

theorem third (num : Count u n) : Count u (fun i => n i/3) := by
  refine num.iterate (fun _ t => unary (t/3)) (Count.const u 0)
    ⟨_,num.bound,fun i j le => by rw [unary_length]; omega⟩ ?_
  intro J a f t _ idx _ prev
  have acc : Count a (fun i => t i/3) := prev
  refine ((((Count.const a 3).mul acc.succ).le idx.succ).select acc.succ acc).congr fun i => ?_
  simp only [decide_eq_true_eq]
  congr 1
  split <;> omega

end Uxn.ZK.Proof.Universal.PublicData

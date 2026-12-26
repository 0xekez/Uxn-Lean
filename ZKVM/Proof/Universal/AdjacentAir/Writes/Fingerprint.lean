import ZKVM.Proof.Universal.AdjacentAir.Scan

/-!
One coordinate distinguishes stdout from stderr, and the low eight
coordinates are the byte. The most significant coefficient of the
fingerprint is always one. It records the exact number of writes even
for a stream beginning with zero bytes.
-/
namespace Uxn.ZK.Proof.Universal.AdjacentAir.Writes
open Proximity Polynomial

def pack : Host.Write → Nat
  | .stdout b => b.toNat
  | .stderr b => 256 + b.toNat

theorem pack_lt (w : Host.Write) : pack w < 2^9 := by
  cases w <;> rename_i b <;> have := b.toNat_lt <;> simp only [pack] <;> omega

theorem pack_injective : Function.Injective pack := by
  intro x y eq
  cases x <;> cases y <;> simp only [pack] at eq
  · exact congrArg _ (UInt8.toNat_inj.mp eq)
  · rename_i a b; have := a.toNat_lt; omega
  · rename_i a b; have := b.toNat_lt; omega
  · exact congrArg _ (UInt8.toNat_inj.mp (Nat.add_left_cancel eq))

def encode (f : Binary) (w : Host.Write) : f.K := f.encode fun i => (pack w).testBit i.val

theorem encode_injective (f : Binary) (wide : 9 ≤ f.width) : Function.Injective (encode f) := by
  intro x y eq
  apply pack_injective
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < f.width
  · exact congrFun (f.encode.injective eq) ⟨i,inside⟩
  have bound : 2^9 ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.testBit_lt_two_pow ((pack_lt x).trans_le bound),
    Nat.testBit_lt_two_pow ((pack_lt y).trans_le bound)]

variable (f : Binary)

def push (alpha t : f.K) (w : Host.Write) := alpha * t + encode f w

def digest (alpha : f.K) (xs : List Host.Write) := xs.foldl (push f alpha) 1

/-- Coefficients of the polynomial are the write sequence in reverse order. -/
noncomputable def fingerprint : List Host.Write → f.K[X]
  | [] => 1
  | w::ws => X * fingerprint ws + C (encode f w)

theorem degree (xs : List Host.Write) :
    fingerprint f xs ≠ 0 ∧ (fingerprint f xs).natDegree = xs.length := by
  induction xs with
  | nil => simp [fingerprint]
  | cons w ws ih =>
    have deg : (fingerprint f (w::ws)).natDegree = ws.length + 1 := by
      rw [fingerprint,natDegree_add_C,natDegree_X_mul ih.1,ih.2]
    exact ⟨fun eq => by rw [eq,natDegree_zero] at deg; omega,deg⟩

theorem injective (wide : 9 ≤ f.width) : Function.Injective (fingerprint f) := by
  intro xs ys
  induction xs generalizing ys with
  | nil =>
    intro eq
    have len := (degree f ys).2.symm.trans ((congrArg natDegree eq.symm).trans (degree f []).2)
    exact (List.length_eq_zero_iff.mp len).symm
  | cons w ws ih =>
    intro eq
    cases ys with
    | nil =>
      have len := (degree f (w::ws)).2.symm.trans ((congrArg natDegree eq).trans (degree f []).2)
      simp at len
    | cons u us =>
      rw [fingerprint,fingerprint] at eq
      have same : w = u := encode_injective f wide (by simpa using congrArg (eval 0) eq)
      subst u
      exact congrArg (w :: ·) (ih (mul_left_cancel₀ X_ne_zero (add_right_cancel eq)))

theorem evaluation (alpha : f.K) (xs : List Host.Write) :
    (fingerprint f xs.reverse).eval alpha = digest f alpha xs := by
  induction xs using List.reverseRecOn with
  | nil => simp [fingerprint,digest]
  | append_singleton xs w ih =>
    simp only [List.reverse_append,List.reverse_singleton,List.singleton_append,fingerprint,
      eval_add,eval_mul,eval_X,eval_C,ih]
    rw [digest,digest,List.foldl_append]
    rfl

theorem roots (wide : 9 ≤ f.width) {xs ys : List Host.Write} (ne : xs ≠ ys) :
    ∃ bad : Finset f.K, bad.card ≤ max xs.length ys.length ∧
      ∀ alpha, digest f alpha xs = digest f alpha ys → alpha ∈ bad := by
  classical
  have nz : fingerprint f xs.reverse - fingerprint f ys.reverse ≠ 0 := by
    intro eq
    exact ne (List.reverse_injective (injective f wide (sub_eq_zero.mp eq)))
  refine ⟨(fingerprint f xs.reverse - fingerprint f ys.reverse).roots.toFinset,
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_),?_⟩
  · refine (natDegree_sub_le ..).trans ?_
    rw [(degree f xs.reverse).2,(degree f ys.reverse).2,List.length_reverse,List.length_reverse]
  · intro alpha eq
    rw [Multiset.mem_toFinset,mem_roots nz,IsRoot.def,eval_sub,evaluation,evaluation,eq,sub_self]

end Uxn.ZK.Proof.Universal.AdjacentAir.Writes

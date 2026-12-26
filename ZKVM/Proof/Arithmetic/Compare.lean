import ZKVM.Proof.Arithmetic.Inverse

/-! Universal tests over a polynomial-size vector and field equality. -/
namespace Uxn.ZK.Proof
open Compute

variable {I : Type} {e : Env I}

theorem Compute.Count.all {n : I → Nat} (a : Count e n) (p : (i : I) → Fin (n i) → Bool)
    (test : ∀ {J : Type} {d : Env J} (g : J → I) (k : (j : J) → Fin (n (g j))),
      Access e d g → Count d (fun j => (k j).val) → Bit d (fun j => p (g j) (k j))) :
    Bit e (fun i => decide (∀ j, p i j = true)) := by
  let check := fun i t => decide (∀ j : Fin (n i), j.val < t → p i j = true)
  have last : Bit e (fun i => check i (n i)) := by
    refine a.iterate (fun i t => [check i t]) ?_ ⟨_,Poly.const 1,fun _ _ _ => le_rfl⟩ ?_
    · simpa [check] using Bit.const e true
    intro J d g t access count lt acc
    let k : (j : J) → Fin (n (g j)) := fun j => ⟨t j,lt j⟩
    have b : Bit d (fun j => check (g j) (t j)) := acc
    refine (b.binary (test g k access count) (· && ·)).congr ?_
    intro j
    simp only [List.cons.injEq,and_true,check]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨prev,here⟩ i hi
      by_cases h : i.val < t j
      · exact prev i h
      · exact (show i = k j from Fin.ext (by simp only [k]; omega)) ▸ here
    · intro h
      exact ⟨fun i hi => h i (by omega),h (k j) (Nat.lt_succ_self _)⟩
  exact last.congr fun _ => by simp [check]

namespace Arithmetic.Value
open Proximity
variable {f : I → Binary} {x y : (i : I) → (f i).K}

theorem sub (a : Value e f x) (b : Value e f y) :
    Value e f (fun i => x i - y i) := by
  refine (a.add b).eq fun i => ?_
  rw [sub_eq_add_neg,neg_eq_of_add_eq_zero_left ((f i).cancel (y i))]

theorem equal (a : Value e f x) (b : Value e f y) :
    Bit e (fun i => decide (x i = y i)) := by
  let p := fun i j => (f i).encode.symm (x i) j == (f i).encode.symm (y i) j
  have each : Bit e (fun i => decide (∀ j, p i j = true)) := by
    apply a.width.all p
    intro J d g k access index
    exact ((a.pull access).coord k index).binary ((b.pull access).coord k index) (· == ·)
  refine each.congr fun i => ?_
  simp [p,← funext_iff]

end Arithmetic.Value
end Uxn.ZK.Proof

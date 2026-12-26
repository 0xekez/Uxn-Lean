import ZKVM.Proof.RO.Risk

/-!
Register tests before the next bit is answered. Both the tests and
their number may depend on the key, all earlier queries and answers,
and the order of those queries. The bound charges their value at
registration. A test may be left unfinished and revisited later.
-/
namespace Uxn.ZK.Proof.RO

def Fair (value : History → Nat) : Prop :=
  ∀ (t : History) k, t.lookup k = none →
    value ((k,false)::t) + value ((k,true)::t) = 2 * value t

def totalValue (value : α → History → Nat) (tests : List α) (t : History) :=
  (tests.map (fun a => value a t)).sum

structure Trials (α : Type) (limit fee : Nat) where
  value : α → History → Nat
  start : History → Bits → List α
  fair : ∀ a, Fair (value a)
  cost : ∀ t : History, t.length < limit → ∀ k, t.lookup k = none →
    totalValue value (start t k) t ≤ fee

namespace Trials
variable {α : Type} {limit fee : Nat}

def registered (start : History → Bits → List α) : History → List α
  | [] => []
  | (k,_)::t => start t k ++ registered start t

private theorem additive (v : α → History → Nat) (xs ys : List α) (t : History) :
    totalValue v (xs ++ ys) t = totalValue v xs t + totalValue v ys t := by
  simp [totalValue]

private theorem fair_total (T : Trials α limit fee) (xs : List α) :
    Fair (totalValue T.value xs) := by
  intro t k h
  induction xs with
  | nil => simp [totalValue]
  | cons x xs ih =>
    simp only [totalValue,List.map_cons,List.sum_cons] at ih ⊢
    have := T.fair x t k h
    omega

def risk (T : Trials α limit fee) : Risk limit fee where
  score t := totalValue T.value (registered T.start t) t
  empty := rfl
  step t ht k hk := by
    simp only [registered]
    rw [fair_total T _ t k hk,additive,Nat.add_comm (totalValue _ (T.start t k) _)]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (T.cost t ht k hk) _)

theorem paid (T : Trials α limit fee) {a : α} {t : History}
    (record : a ∈ registered T.start t) : T.value a t ≤ T.risk.score t := by
  change T.value a t ≤ totalValue T.value (registered T.start t) t
  generalize registered T.start t = xs at record ⊢
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.mem_cons] at record
    simp only [totalValue,List.map_cons,List.sum_cons] at ih ⊢
    rcases record with rfl|member
    · exact Nat.le_add_right ..
    · exact (ih member).trans (Nat.le_add_left ..)

end Trials
end Uxn.ZK.Proof.RO

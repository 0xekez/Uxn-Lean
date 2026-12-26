import ZKVM.Proof.RO.Risk

/-!
Stop a score the first time it reaches a threshold. In particular a
later mismatch cannot erase evidence of a large agreement at a cut
in the history. The table is in reverse chronological order.
-/
namespace Uxn.ZK.Proof.RO.Risk

variable {Q F G : Nat}

def add (r : Risk Q F) (s : Risk Q G) : Risk Q (F+G) where
  score t := r.score t + s.score t
  empty := by rw [r.empty,s.empty,Nat.zero_add]
  step t len k new := by
    have := r.step t len k new
    have := s.step t len k new
    omega

def scale (r : Risk Q F) (c : Nat) : Risk Q (c*F) where
  score t := c * r.score t
  empty := by rw [r.empty,Nat.mul_zero]
  step t len k new := by
    rw [← Nat.mul_add,← Nat.mul_add,Nat.mul_left_comm 2]
    exact Nat.mul_le_mul_left _ (r.step t len k new)

private def freeze (r : Risk Q F) (z : Nat) : History → Nat
  | [] => 0
  | p::t =>
    let old := freeze r z t
    if z ≤ old then old else r.score (p::t)

private theorem active (r : Risk Q F) (z : Nat) (t : History) (lt : freeze r z t < z) :
    freeze r z t = r.score t := by
  cases t with
  | nil => exact r.empty.symm
  | cons p t =>
    rw [freeze] at lt ⊢
    split at lt
    · omega
    · next no => rw [if_neg no]

def stop (r : Risk Q F) (z : Nat) : Risk Q F where
  score := freeze r z
  empty := rfl
  step t len k new := by
    simp only [freeze]
    split
    · omega
    · next h =>
      rw [active r z t (by omega)]
      exact r.step t len k new

theorem stopped {t u : History} {r : Risk Q F} {z : Nat}
    (past : t <:+ u) (paid : z ≤ r.score t) : z ≤ (r.stop z).score u := by
  obtain ⟨xs,rfl⟩ := past
  change z ≤ freeze r z (xs ++ t)
  induction xs with
  | nil =>
    by_contra! lt
    rw [List.nil_append] at lt
    rw [active r z t lt] at lt
    omega
  | cons p xs ih => rw [List.cons_append,freeze,if_pos ih]; exact ih

end Uxn.ZK.Proof.RO.Risk

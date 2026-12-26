import ZKVM.Proof.RO.Cut
import ZKVM.Proof.RO.PartialDigest

/-!
The contents of a new query can name digests, e.g. the two children
in a Merkle node. Pair each name with all active frames, and also
each newly active frame with all older names. Charge only predictions
that still need at least n bits to match. All tests start before the
answer to the current key is known.
-/
namespace Uxn.ZK.Proof.RO

structure References (L : Nat) where
  names : Bits → List Coins
  size : ∀ s, (names s).length ≤ L

namespace References
variable {L n Q : Nat} (a : References L)

private def pair (s u : Bits) := (a.names u).map (s,·)

private def pending (t : History) (k : Bits) :=
  let u := frameOf k
  ((u::frames t).flatMap fun s => a.pair s u) ++ (frames t).flatMap (a.pair u)

private theorem flat_bound {α β : Type} (xs : List α) (f : α → List β)
    (size : ∀ x, (f x).length ≤ L) : (xs.flatMap f).length ≤ xs.length * L := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (size x)

private theorem pending_size (t : History) (k : Bits) (limit : t.length < Q) :
    (a.pending t k).length ≤ 2*Q*L := by
  have size (s u : Bits) : (a.pair s u).length ≤ L := by simpa [pair] using a.size u
  rw [pending,List.length_append]
  refine (Nat.add_le_add (flat_bound _ _ (fun s => size s _))
    (flat_bound _ _ (size _))).trans ?_
  rw [← Nat.add_mul]
  apply Nat.mul_le_mul_right
  simp only [List.length_cons,frames,List.length_map]
  omega

private def score (n : Nat) (p : Bits × Coins) := (predicts p.1 p.2).value (3*n)

private def start (n : Nat) (t : History) (k : Bits) :=
  (a.pending t k).filter fun p => decide (score n p t ≤ 2^(2*n))

def trials (Q n : Nat) : Trials (Bits × Coins) Q (2^(2*n) * (2*Q*L)) where
  value := score n
  start := a.start n
  fair _ := Coordinates.fair_value _ _
  cost t len k _ := by
    unfold totalValue
    refine (List.sum_le_card_nsmul _ (2^(2*n)) ?_).trans ?_
    · intro x m
      obtain ⟨p,h,rfl⟩ := List.mem_map.mp m
      exact of_decide_eq_true (List.mem_filter.mp h).2
    · rw [Nat.nsmul_eq_mul,List.length_map,Nat.mul_comm]
      exact Nat.mul_le_mul_left _ ((List.length_filter_le ..).trans (a.pending_size t k len))

variable {t g : History} {s u : Bits} {d : Coins}

private theorem assign {k : Bits} (occurs : d ∈ a.names u)
    (link : (s ∈ frameOf k :: frames t ∧ u = frameOf k) ∨
      (u ∈ frames t ∧ s = frameOf k)) (low : ¬ Block.Matches n t s d) :
    (s,d) ∈ a.start n t k := by
  refine List.mem_filter.mpr ⟨?_,decide_eq_true (Nat.le_of_not_lt low)⟩
  rcases link with ⟨old,rfl⟩|⟨old,rfl⟩
  · exact List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨_,old,List.mem_map.mpr ⟨_,occurs,rfl⟩⟩)
  · exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨_,old,List.mem_map.mpr ⟨_,occurs,rfl⟩⟩)

private theorem listed (cut : Cut u t g) (occurs : d ∈ a.names u) (active : s ∈ frames g)
    (low : ¬ Block.Matches n t s d) : (s,d) ∈ Trials.registered (a.start n) g := by
  obtain ⟨k,b,rfl,xs,rfl⟩ := cut
  induction xs with
  | nil =>
    rw [List.nil_append,Trials.registered]
    exact List.mem_append_left _ (a.assign occurs (.inl ⟨active,rfl⟩) low)
  | cons p xs ih =>
    obtain ⟨j,c⟩ := p
    let r := xs ++ (k,b)::t
    change s ∈ frameOf j :: frames r at active
    rw [List.cons_append,Trials.registered]
    by_cases old : s ∈ frames r
    · exact List.mem_append_right _ (ih old)
    · have eq := (List.mem_cons.mp active).resolve_right old
      have mem : frameOf k ∈ frames r := by
        simp [r,frames]
      refine List.mem_append_left _ (a.assign occurs (.inr ⟨mem,eq⟩) ?_)
      unfold Block.Matches
      rw [prediction_cost old]
      exact Nat.not_lt_of_ge Nat.one_le_two_pow

theorem early (cut : Cut u t g) (occurs : d ∈ a.names u) (seen : Answered g s (3*n) d)
    (pos : 0 < n) (clean : (a.trials Q n).risk.score g < 2^(3*n)) : Block.Matches n t s d := by
  by_contra low
  have mem := a.listed cut occurs (recorded (seen 0 (by omega))) low
  exact Nat.not_le_of_lt clean (seen.score.symm.le.trans ((a.trials Q n).paid mem))

end References
end Uxn.ZK.Proof.RO

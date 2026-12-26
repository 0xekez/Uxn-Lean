import ZKVM.Proof.RO.PairScore

/-!
A birthday bound for the bit oracle. Start comparing two blocks before
the first bit of the later block is read. The coordinates of the earlier
block can still be completely or partially unknown at that instant.
-/
namespace Uxn.ZK.Proof.RO.Block

private def pairs (t : History) (k : Bits) :=
  if frameOf k ∈ frames t then [] else (frames t).map (frameOf k, ·)

private theorem listed {s u : Bits} {t : History} (ne : s ≠ u)
    (left : s ∈ frames t) (right : u ∈ frames t) :
    (s,u) ∈ Trials.registered pairs t ∨ (u,s) ∈ Trials.registered pairs t := by
  induction t with
  | nil => contradiction
  | cons p t ih =>
    obtain ⟨k,b⟩ := p
    rw [Trials.registered]
    change s ∈ frameOf k :: frames t at left
    change u ∈ frameOf k :: frames t at right
    by_cases a : s ∈ frames t
    · by_cases d : u ∈ frames t
      · rcases ih a d with l|r
        · exact .inl (List.mem_append_right _ l)
        · exact .inr (List.mem_append_right _ r)
      · have eq := (List.mem_cons.mp right).resolve_right d
        subst u
        exact .inr (List.mem_append_left _ (by
          rw [pairs,if_neg d]
          exact List.mem_map.mpr ⟨_,a,rfl⟩))
    · have eq := (List.mem_cons.mp left).resolve_right a
      subst s
      exact .inl (List.mem_append_left _ (by
        rw [pairs,if_neg a]
        exact List.mem_map.mpr ⟨_,(List.mem_cons.mp right).resolve_left ne.symm,rfl⟩))

def comparisons (limit n : Nat) : Trials (Bits × Bits) limit limit where
  value x := (compare x.1 x.2).value n
  start := pairs
  fair _ := Coordinates.fair_value _ _
  cost t ht k _ := by
    unfold pairs
    split
    · simp [totalValue]
    · next fresh =>
      simp only [totalValue,List.map_map,Function.comp_def,price fresh]
      simp only [List.map_const',List.sum_replicate_nat,Nat.mul_one]
      simpa [frames] using ht.le

def Collision (n : Nat) (t : History) := ∃ s u, Same t n s u

theorem collision_score {t : History} {n : Nat} (positive : 0 < n) (limit : Nat)
    (hit : Collision n t) : 2^n ≤ (comparisons limit n).risk.score t := by
  obtain ⟨s,u,h⟩ := hit
  obtain ⟨_,left,right⟩ := h.2 0 positive
  rcases listed h.1 (recorded left) (recorded right) with a|b
  · exact h.score.symm.le.trans ((comparisons limit n).paid a)
  · exact h.symm.score.symm.le.trans ((comparisons limit n).paid b)

/-- Any Boolean event entailing a collision in the final history of
a read-only interaction has probability at most Q² / 2^n. -/
theorem collision_bound {f : Read Bool} {Q n m : Nat} (path : Reads Q f)
    (positive : 0 < n) (room : Q ≤ m)
    (evidence : ∀ r, (f {tape := r}).1 = true → Collision n (f {tape := r}).2.table) :
    Game.wins m (fun r => (f {tape := r}).1) * 2^n ≤ 2^m * Q^2 := by
  have bound := (comparisons Q n).risk.bound path [] m (2^n) (by simp) room
    (fun r h => collision_score positive Q (evidence r h))
  rwa [Risk.empty,Nat.zero_add,← Nat.pow_two] at bound

end Uxn.ZK.Proof.RO.Block

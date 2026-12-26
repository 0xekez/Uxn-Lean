import ZKVM.Proof.RO.PairScore
import ZKVM.Proof.RO.Interaction

/-!
A trial that predicts one specific answer. Previously read positions
need not form a prefix of the request. A correct revealed bit doubles
the score, an incorrect bit sets it to zero and an unread bit leaves
it unchanged.
-/
namespace Uxn.ZK.Proof.RO

def predicts (s : Bits) (v : Coins) : Coordinates where
  point i t := Block.equalBit (t.lookup (key s i)) (some (v i))
  fair i t k missing := by
    by_cases same : key s i = k
    · subst k
      simp only [List.lookup,beq_self_eq_true,missing]
      cases v i <;> rfl
    · simp [List.lookup,beq_eq_false_iff_ne.mpr same,Nat.two_mul]
  separate k := by
    obtain ⟨j,out⟩ := coordinate k
    exact ⟨j,fun i ne t b => by simp [List.lookup,beq_eq_false_iff_ne.mpr (out i ne s)]⟩

def Answered (t : History) (s : Bits) (n : Nat) (v : Coins) :=
  ∀ i < n, t.lookup (key s i) = some (v i)

variable {n : Nat} {s : Bits} {v : Coins} {t : History}

theorem prediction_cost (new : s ∉ frames t) (v : Coins) (n : Nat) :
    (predicts s v).value n t = 1 := by
  refine ((predicts s v).fixed n t 1 ?_).trans (one_pow _)
  intro i _
  simp [predicts,untouched new,Block.equalBit]

theorem Answered.score (h : Answered t s n v) : (predicts s v).value n t = 2^n := by
  apply Coordinates.fixed
  intro i hi
  simp [predicts,h i hi,Block.equalBit]

private theorem stored {k : Bits} {b : Bool} (hit : t.lookup k = some b) :
    k ∈ t.map Prod.fst := by
  induction t with
  | nil => contradiction
  | cons p t ih =>
    simp only [List.lookup] at hit
    split at hit
    · next eq => exact List.mem_cons.mpr (.inl (beq_iff_eq.mp eq))
    · exact List.mem_cons.mpr (.inr (ih hit))

theorem Answered.length (h : Answered t s n v) : n ≤ t.length := by
  have unique : ((List.range n).map (key s)).Nodup :=
    List.nodup_range.map (fun _ _ eq => (key_injective eq).1)
  have sub : (List.range n).map (key s) ⊆ t.map Prod.fst := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hk
    exact stored (h i (List.mem_range.mp hi))
  simpa using unique.length_le_of_subset sub

theorem Reads.length {f : Read α} (r : Reads n f) (h : Oracle) :
    (f h).2.table.length ≤ h.table.length + n := by
  induction r generalizing h with
  | result => exact Nat.le_add_right ..
  | @query n k next more ih =>
    have le : (bit k h).2.table.length ≤ h.table.length + 1 := by
      unfold bit Oracle.answer
      cases h.table.lookup k <;> simp
    exact (ih (bit k h).1 (bit k h).2).trans (by omega)

end Uxn.ZK.Proof.RO

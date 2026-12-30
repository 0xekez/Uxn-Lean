import ZKVM.Transparent.CloseFrames

/-! In the reordered experiment a reference to an inactive frame
predicts all 3n bits. At activation, compare the frame's digest to the
names carried by this frame and every older frame. -/
namespace Uxn.ZK.Proof.Accounting
open RO
open private References.pair References.flat_bound from ZKVM.Proof.RO.References

variable {n Q L : Nat} {t g : History} {s u : Bits} {d : Coins} (a : References L)

private def start (t : History) (k : Bits) :=
  let s := frameOf k
  if s ∈ frames t then [] else (s::frames t).flatMap (References.pair a s)

private def bets (Q l : Nat) : Trials (Bits × Coins) Q (Q*L) where
  value p := (predicts p.1 p.2).value l
  start := start a
  fair _ := Coordinates.fair_value _ _
  cost t lt k _ := by
    simp only [start,totalValue]
    split
    · simp
    · next fresh =>
      have size (u : Bits) : (References.pair a (frameOf k) u).length ≤ L := by
        simpa [References.pair] using a.size u
      refine (List.sum_le_card_nsmul _ 1 ?_).trans ?_
      · intro x h
        obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
        obtain ⟨u,_,mem⟩ := List.mem_flatMap.mp hp
        obtain ⟨d,_,rfl⟩ := List.mem_map.mp mem
        exact (prediction_cost fresh _ _).le
      · rw [Nat.nsmul_eq_mul,Nat.mul_one,List.length_map]
        refine (References.flat_bound _ _ size).trans (Nat.mul_le_mul_right _ ?_)
        simpa [frames] using lt

private theorem registered (name : d ∈ a.names u) (su : s ∈ frames g) (hu : u ∈ frames g)
    (absent : s ∉ frames (Replies.before u g)) :
    (s,d) ∈ Trials.registered (start a) g := by
  induction g with
  | nil => contradiction
  | cons p t ih =>
    obtain ⟨k,b⟩ := p
    rw [Trials.registered]
    by_cases old : u ∈ frames t
    · rw [Replies.before,if_pos old] at absent
      by_cases earlier : s ∈ frames t
      · exact List.mem_append_right _ (ih earlier old absent)
      · have eq : s = frameOf k := (List.mem_cons.mp su).resolve_right earlier
        subst s
        refine List.mem_append_left _ ?_
        simp only [start,if_neg earlier]
        exact List.mem_flatMap.mpr ⟨u,List.mem_cons.mpr (.inr old),List.mem_map.mpr ⟨_,name,rfl⟩⟩
    · rw [Replies.before,if_neg old] at absent
      have eq : s = frameOf k := (List.mem_cons.mp su).resolve_right absent
      have eq' : u = frameOf k := (List.mem_cons.mp hu).resolve_right old
      subst s u
      refine List.mem_append_left _ ?_
      simp only [start,if_neg old]
      exact List.mem_flatMap.mpr ⟨_,List.mem_cons_self,List.mem_map.mpr ⟨_,name,rfl⟩⟩

def Ordered (n : Nat) (g : History) :=
  ∀ {s u : Bits} {d : Coins}, u ∈ frames g → d ∈ a.names u → Answered g s (3*n) d →
    s ∈ frames (Replies.before u g)

theorem orderGuard (pos : 0 < n) (Q : Nat) : Guard Q (3*n) (Q*L) (Ordered a n) := by
  refine ⟨1,_,by decide,by rw [one_mul],(bets a Q (3*n)).risk,?_⟩
  intro g _ low s u d active name seen
  rw [Nat.mul_one] at low
  by_contra absent
  have hit := registered a name (recorded (seen 0 (by omega))) active absent
  exact Nat.not_le_of_lt low (seen.score.symm.le.trans ((bets a Q (3*n)).paid hit))

theorem distinctGuard (pos : 0 < n) (Q : Nat) :
    Guard Q (3*n) Q (fun g => ¬ Block.Collision (3*n) g) := by
  refine ⟨1,_,by decide,by rw [one_mul],(Block.comparisons Q (3*n)).risk,?_⟩
  intro g _ low collision
  rw [Nat.mul_one] at low
  exact Nat.not_le_of_lt low (Block.collision_score (by omega) Q collision)

private theorem positive {l i : Nat} (hi : i < l) (ok : 0 < (predicts s d).value l t) :
    0 < (predicts s d).point i t := by
  induction l with
  | zero => omega
  | succ l ih =>
    rw [Coordinates.value] at ok
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|lt
    · exact Nat.pos_of_mul_pos_right ok
    · exact ih lt (Nat.pos_of_mul_pos_left ok)

theorem Full.answer (full : Full (3*n) t g) (hit : Block.Matches n t s d) :
    Answered g s (3*n) d := by
  intro i lt
  obtain ⟨b,old,now⟩ := full s hit.active i lt
  have value := positive lt ((Nat.two_pow_pos _).trans hit)
  rw [now]
  by_cases eq : b = d i
  · rw [eq]
  · simp [predicts,old,Block.equalBit,eq] at value

theorem Full.matches (full : Full (3*n) t g) (pos : 0 < n) (active : s ∈ frames t)
    (seen : Answered g s (3*n) d) : Block.Matches n t s d := by
  have old : Answered t s (3*n) d := by
    intro i lt
    obtain ⟨b,p,q⟩ := full s active i lt
    exact p.trans (q.symm.trans (seen i lt))
  rw [Block.Matches,old.score]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem Full.lookup (full : Full (3*n) t g) (pos : 0 < n) (unique : ¬ Block.Collision (3*n) g)
    (active : s ∈ frames t) {data : Bits} (seen : Answered g s (3*n) (Merkle.asCoins data)) :
    Merkle.lookupFrame n t data = some s := by
  unfold Merkle.lookupFrame
  cases e : List.find? _ _ with
  | none =>
    exact (List.find?_eq_none.mp e s active (decide_eq_true (full.matches pos active seen))).elim
  | some u =>
    have hit := List.find?_some e
    simp only [decide_eq_true_eq] at hit
    by_cases same : s = u
    · rw [same]
    · exact (unique ⟨s,u,same,fun i lt => ⟨_,seen i lt,full.answer hit i lt⟩⟩).elim

end Uxn.ZK.Proof.Accounting

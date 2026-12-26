import ZKVM.Proof.RO.Guess

/-!
A frame and the preceding history fix a set of bad replies. There may be many such
replies, with different widths for different frames. A width of n+k
permits 2^k exceptional answers. Charge a frame when its first bit
is requested and keep its trial active across all subsequent reads.
-/
namespace Uxn.ZK.Proof.RO

structure Replies where
  extra : Bits → Nat
  bad : History → Bits → List Coins
  small : ∀ t s, (bad t s).length ≤ 2^(extra s)

namespace Replies

/-- History just before the oldest request in the specified frame.
The oracle stores its newest answers first. -/
def before (s : Bits) : History → History
  | [] => []
  | _::t => if s ∈ frames t then before s t else t

def Hit (a : Replies) (n : Nat) (t : History) :=
  ∃ s v, v ∈ a.bad (before s t) s ∧ Answered t s (n+a.extra s) v

private def start (a : Replies) (Q : Nat) (t : History) (k : Bits) :=
  let s := frameOf k
  if s ∈ frames t ∨ Q < a.extra s then [] else (a.bad t s).map (s,·)

private def scale (a : Replies) (Q n : Nat) (p : Bits × Coins) (t : History) :=
  2^(Q-a.extra p.1) * (predicts p.1 p.2).value (n+a.extra p.1) t

private def trials (a : Replies) (Q n : Nat) : Trials (Bits × Coins) Q (2^Q) where
  value := a.scale Q n
  start := a.start Q
  fair p t k fresh := by
    simp only [scale]
    rw [← Nat.mul_add,Coordinates.fair_value _ _ t k fresh,Nat.mul_left_comm]
  cost t _ k _ := by
    simp only [start]
    split
    · simp [totalValue]
    · next ok =>
      obtain ⟨new,fit⟩ := not_or.mp ok
      have le := Nat.le_of_not_lt fit
      simp only [totalValue,List.map_map,Function.comp_def,scale,prediction_cost new,Nat.mul_one,
        List.map_const',List.sum_replicate_nat]
      refine (Nat.mul_le_mul_right _ (a.small _ _)).trans ?_
      rw [← Nat.pow_add,Nat.add_sub_of_le le]

private theorem listed {a : Replies} {s : Bits} {v : Coins} {t : History} {Q : Nat}
    (member : v ∈ a.bad (before s t) s) (fit : a.extra s ≤ Q) (active : s ∈ frames t) :
    (s,v) ∈ Trials.registered (a.start Q) t := by
  induction t with
  | nil => contradiction
  | cons p t ih =>
    obtain ⟨k,b⟩ := p
    rw [Trials.registered]
    rw [before] at member
    by_cases old : s ∈ frames t
    · rw [if_pos old] at member
      exact List.mem_append_right _ (ih member old)
    · rw [if_neg old] at member
      have eq := (List.mem_cons.mp active).resolve_right old
      change s = frameOf k at eq
      subst s
      refine List.mem_append_left _ ?_
      simp only [start,if_neg (not_or.mpr ⟨old,Nat.not_lt_of_ge fit⟩)]
      exact List.mem_map.mpr ⟨v,member,rfl⟩

private theorem score {a : Replies} {n Q : Nat} {t : History}
    (pos : 0 < n) (limit : t.length ≤ Q) (hit : a.Hit n t) :
    2^n * 2^Q ≤ (a.trials Q n).risk.score t := by
  obtain ⟨s,v,member,seen⟩ := hit
  have fit : a.extra s ≤ Q := by have := seen.length; omega
  have reg := listed member fit (recorded (seen 0 (by omega)))
  refine le_trans ?_ ((a.trials Q n).paid reg)
  change 2^n * 2^Q ≤ 2^(Q-a.extra s) * (predicts s v).value (n+a.extra s) t
  rw [seen.score,← Nat.pow_add,← Nat.pow_add,show Q-a.extra s+(n+a.extra s) = n+Q by omega]

theorem bound (a : Replies) (play : Interaction) {Q n m : Nat} (reads : ∀ c, Reads Q (play c))
    (pos : 0 < n) (room : Q ≤ (m+1)/2)
    (hit : ∀ c r, (play c {tape := r}).1 = true → a.Hit n (play c {tape := r}).2.table) :
    Game.wins m play.outcome * 2^n ≤ 2^m * Q := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos Q)
  rw [Nat.mul_assoc,Nat.mul_assoc]
  refine play.bound m _ reads (a.trials Q n).risk ?_ room
  intro c r win
  have len := (reads c).length {tape := r}
  exact score pos (by simpa using len) (hit c r win)

end Replies
end Uxn.ZK.Proof.RO

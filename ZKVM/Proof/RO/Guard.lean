import ZKVM.Proof.RO.FrozenTree

/-!
A guard is an invariant of the queried history with a concrete
exception probability. Guards compose without any independence
assumption and can use different integer scales for their scores.
-/
namespace Uxn.ZK.Proof.RO
open private Replies.trials Replies.score from ZKVM.Proof.RO.Replies

def Guard (Q n cost : Nat) (P : History → Prop) :=
  ∃ w fee : Nat, 0 < w ∧ fee ≤ w * cost ∧ ∃ r : Risk Q fee,
    ∀ t : History, t.length ≤ Q → r.score t < 2^n * w → P t

namespace Guard
variable {Q n c d m : Nat} {P R : History → Prop}

theorem and (a : Guard Q n c P) (b : Guard Q n d R) :
    Guard Q n (c+d) (fun t => P t ∧ R t) := by
  obtain ⟨w,f,wp,fc,r,pr⟩ := a
  obtain ⟨v,g,vp,gd,s,ps⟩ := b
  refine ⟨w*v,_,Nat.mul_pos wp vp,?_,(r.scale v).add (s.scale w),?_⟩
  · rw [Nat.mul_add,Nat.mul_assoc w v d,Nat.mul_comm w v,Nat.mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ fc) (Nat.mul_le_mul_left _ gd)
  · intro t len low
    change v*r.score t + w*s.score t < 2^n*(w*v) at low
    constructor
    · apply pr t len
      apply Nat.lt_of_mul_lt_mul_left (a := v)
      rw [Nat.mul_left_comm v,Nat.mul_comm v w]
      omega
    · apply ps t len
      apply Nat.lt_of_mul_lt_mul_left (a := w)
      rw [Nat.mul_left_comm w]
      omega

theorem bound (a : Guard Q n c P) (play : Interaction)
    (reads : ∀ r, Reads Q (play r)) (room : Q ≤ (m+1)/2)
    (fail : ∀ r h, (play r {tape := h}).1 = true → ¬ P (play r {tape := h}).2.table) :
    Game.wins m play.outcome * 2^n ≤ 2^m * (Q*c) := by
  obtain ⟨w,f,wp,fc,r,ok⟩ := a
  apply Nat.le_of_mul_le_mul_right _ wp
  rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc Q,Nat.mul_comm c w]
  refine (play.bound m _ reads r ?_ room).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ fc))
  intro coins h win
  have len := (reads coins).length {tape := h}
  exact Nat.le_of_not_lt fun lt => fail coins h win (ok _ (by simpa using len) lt)

theorem replies (Q : Nat) (a : Replies) (pos : 0 < n) :
    Guard Q n 1 (fun t => ¬ a.Hit n t) := by
  refine ⟨2^Q,_,Nat.two_pow_pos _,by rw [Nat.mul_one],(Replies.trials a Q n).risk,?_⟩
  exact fun _ len low hit => Nat.not_le_of_lt low (Replies.score pos len hit)

theorem references {L : Nat} (Q : Nat) (a : References L) (pos : 0 < n) :
    Guard Q n (2*Q*L+Q) (a.Good Q n) := by
  refine ⟨2^(2*n),_,Nat.two_pow_pos _,?_,a.risk Q n,?_⟩
  · rw [Nat.mul_add]
  · intro t _ low
    rw [← Nat.pow_add,show n+2*n = 3*n by omega] at low
    exact a.good pos low

end Guard
end Uxn.ZK.Proof.RO

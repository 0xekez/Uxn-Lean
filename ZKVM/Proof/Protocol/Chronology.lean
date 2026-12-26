import ZKVM.Proof.Protocol.Frames

/-!
A message records the previous reply. If the later challenge is
started before the earlier one, this record is a prediction. Even
partially read replies are covered by the references bound.
-/
namespace Uxn.ZK.Proof.Protocol
open RO

noncomputable def root (n : Nat) (s : Bits) := (parse n s).1.root

noncomputable def previous (n : Nat) : References 1 where
  names s := [Merkle.asCoins (((parse n s).2.head?.map Message.reply).getD [])]
  size _ := Nat.le_refl _

def Logged (n : Nat) (g : History) : Prefix → Prop
  | [] => True
  | m::ms => Block.Observed g (m.commit.width n) (frame n m.commit ms) m.reply ∧ Logged n g ms

variable {n Q : Nat} {g t : History} {s d : Bits} {m : Message} {ms : Prefix}

theorem answered {l : Nat} (seen : Block.Observed g l s d) :
    Answered g s l (Merkle.asCoins d) := by
  intro i hi
  rw [seen.2 i hi,Merkle.asCoins,List.getElem?_eq_getElem (hi.trans_eq seen.1.symm)]
  rfl

theorem Logged.active (log : Logged n g (m::ms)) (pos : 0 < n) :
    frame n m.commit ms ∈ frames g :=
  recorded (answered log.1 0 (by have := m.commit.wide n; omega))

theorem before_eq (old : t <:+ g) (hit : s ∈ frames t) :
    Replies.before s g = Replies.before s t := by
  obtain ⟨xs,rfl⟩ := old
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    have prev : s ∈ frames (xs ++ t) :=
      ((List.suffix_append xs t).map (fun q => frameOf q.1)).subset hit
    rw [List.cons_append,Replies.before,if_pos prev,ih]

theorem Logged.earlier {next : Message} (log : Logged n g (next::m::ms))
    (good : (previous n).Good Q n g) (pos : 0 < n) :
    frame n m.commit ms ∈ frames (Replies.before (frame n next.commit (m::ms)) g) := by
  have name : Merkle.asCoins m.reply ∈ (previous n).names (frame n next.commit (m::ms)) := by
    simp [previous,parse_frame]
  have read : Answered g (frame n m.commit ms) (3*n) (Merkle.asCoins m.reply) :=
    fun i lt => answered log.2.1 i (lt.trans_le (m.commit.wide n))
  exact (good.timely (first_cut (log.active pos)) name read).active

end Uxn.ZK.Proof.Protocol

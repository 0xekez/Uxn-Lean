import ZKVM.Proof.Protocol.View

/-!
A local interactive soundness criterion. Fix the earlier rounds and
any next commitment and table. At most a 2^(-n) fraction of replies
may break the invariant. The earlier transcript can be arbitrary.
-/
namespace Uxn.ZK.Proof.Protocol
open RO

structure Rule (n : Nat) where
  safe : List Entry → Prop
  init : safe []
  step : ∀ (xs : List Entry) (c : Commit) (rows : Rows),
    ∃ bad : List Bits, bad.length ≤ 2^(2*n+c.extra) ∧
      ∀ d : Bits, d.length = c.width n → safe xs → d ∉ bad →
        safe (⟨⟨c,d⟩,rows⟩ :: xs)

namespace Rule
variable {n Q : Nat} (r : Rule n)

/-- Select the exceptional answers before the first bit of the frame.
This list occurs only in the security proof. -/
private noncomputable def bad (t : History) (p : Commit × Prefix) :=
  (r.step (view n t p.2) p.1 (table n t p.1)).choose

noncomputable def replies : Replies where
  extra s := 2*n + (parse n s).1.extra
  bad t s := (r.bad t (parse n s)).map Merkle.asCoins
  small t s := by
    rw [List.length_map]
    exact (r.step _ _ _).choose_spec.1

variable {g : History} {m : Message} {ms : Prefix}

theorem avoid (log : Logged n g (m::ms)) (clean : ¬ r.replies.Hit n g) :
    m.reply ∉ r.bad (Replies.before (frame n m.commit ms) g) (m.commit,ms) := by
  intro mem
  apply clean
  refine ⟨frame n m.commit ms,Merkle.asCoins m.reply,?_,?_⟩
  · simp only [replies,parse_frame]
    exact List.mem_map.mpr ⟨_,mem,rfl⟩
  · simp only [replies,parse_frame]
    exact answered log.1

theorem holds (log : Logged n g ms) (pos : 0 < n) (order : (previous n).Good Q n g)
    (clean : ¬ r.replies.Hit n g) : r.safe (view n g ms) := by
  induction ms with
  | nil => exact r.init
  | cons m ms ih =>
    rw [view]
    have earlier : r.safe (view n (Replies.before (frame n m.commit ms) g) ms) := by
      cases ms with
      | nil => exact r.init
      | cons a as =>
        rw [← view_eq (first_cut (log.active pos)).past (log.earlier order pos)]
        exact ih log.2
    exact (r.step _ m.commit _).choose_spec.2 m.reply log.1.1 earlier (r.avoid log clean)

def Faithful (g : History) :=
  ∀ ms, Logged n g ms → r.safe (view n g ms) ∧ ∀ e ∈ view n g ms, Opens n g e

theorem guard (Q : Nat) (pos : 0 < n) : Guard Q n (10*Q+1) r.Faithful := by
  have order := Guard.references Q (previous n) pos
  have trees := Guard.references Q (Merkle.references (root n)) pos
  obtain ⟨w,f,wp,fc,score,h⟩ := (order.and trees).and (Guard.replies Q r.replies pos)
  refine ⟨w,f,wp,fc.trans_eq (congrArg (w * ·) (by omega)),score,?_⟩
  intro g len low ms log
  obtain ⟨⟨early,bound⟩,clean⟩ := h g len low
  exact ⟨r.holds log pos early clean,log.opens pos early bound⟩

theorem wins (play : Interaction) {m : Nat} (reads : ∀ c, Reads Q (play c))
    (pos : 0 < n) (room : Q ≤ (m+1)/2)
    (fail : ∀ c h, (play c {tape := h}).1 = true → ¬ r.Faithful (play c {tape := h}).2.table) :
    Game.wins m play.outcome * 2^n ≤ 2^m * (Q*(10*Q+1)) :=
  (r.guard Q pos).bound play reads room fail

end Rule
end Uxn.ZK.Proof.Protocol

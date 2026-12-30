import ZKVM.Proof.Protocol.View

/-!
A local interactive soundness criterion. Fix the earlier rounds and
any next commitment and table. At most a 2^(-n) fraction of replies
may break the invariant. The earlier transcript can be arbitrary.
-/
namespace Uxn.ZK.Proof.Protocol
open RO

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

def Faithful (g : History) :=
  ∀ ms, Logged n g ms → r.safe (view n g ms) ∧ ∀ e ∈ view n g ms, Opens n g e

end Rule
end Uxn.ZK.Proof.Protocol

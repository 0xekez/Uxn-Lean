import ZKVM.Proof.Universal.Fri.Sent

/-!
The application supplies a scalar codeword, the earlier layers and a
local check that holds at every point. Perfect completeness is for all
initial oracles and all security parameters, including zero. For the
converse see Plan.sound, which uses Plan.rule with any earlier rule.
-/
namespace Uxn.ZK.Proof.Universal.Fri.Plan
open Proximity Protocol
variable {f : Binary} {n p h : Nat} {a : Plan f n p h}
    {older : List Layer} {g : Oracle} {z : Batch} {w : Point h → f.K}

theorem Sent.accept (sent : a.Sent h older w z g) (count : older.length = p)
    (sizes : a.Fits older) (code : w ∈ rs (a.domain.points h) (degree 0 h))
    (localOk : ∀ i, a.Holds (entries older) i (w i)) :
    Protocol.verify n a.test (a.transcript z) g = (true,g) := by
  have shape : Layout n p h ((entries z.layers).map Protocol.Entry.message) := by
    rw [messages]
    exact ⟨by rw [List.length_map,sent.size,count],sent.shape⟩
  have enough : Covered (openings (answers z.all (a.requests z.messages z.final.reply)))
      (a.requests ((entries z.layers).map Protocol.Entry.message) z.final.reply) := by
    rw [messages]
    exact delivered (a.sized z.final sent.depths sent.drop sizes)
  have pass := a.complete (e := entry z.final) shape sent.width
    (answers_valid z.all (a.requests z.messages z.final.reply)) enough
    (by change table f z h ∈ _; rw [sent.top]; exact code)
    (by rw [messages]; exact fun j lt => sent.folded j lt lt)
    (by rw [entries_drop,sent.drop]
        change ∀ i, a.Holds (entries older) i (table f z h i)
        rw [sent.top]
        exact localOk)
  change a.test ((entries z.all).map Protocol.Entry.message) _ = true at pass
  rw [messages] at pass
  rw [transcript,verify_finish _ sent.ready]
  exact congrArg (·,g) pass

theorem prove_verify (a : Plan f n p h) (count : older.length = p)
    (ready : Ready n g older) (sizes : a.Fits older)
    (code : w ∈ rs (a.domain.points h) (degree 0 h))
    (localOk : ∀ i, a.Holds (entries older) i (w i)) :
    let out := a.prove older w g
    Protocol.verify n a.test out.1 out.2 = (true,out.2) := by
  exact (a.sent h (le_refl _) w ready code).accept count sizes code localOk

end Uxn.ZK.Proof.Universal.Fri.Plan

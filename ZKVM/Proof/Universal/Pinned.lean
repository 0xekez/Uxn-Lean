import ZKVM.Proof.Universal.Message
import ZKVM.Proof.Universal.Fri

/-! The oldest layer binds the exact public input and output. The
statement can be stripped during serialization and restored on receipt. -/
namespace Uxn.ZK.Proof.Universal
open Proximity Protocol Geometry

namespace Fri.Plan
variable {f : Binary} {h n : Nat} {a : Plan f n 3 h} {g : Oracle} {z : Proximity.Batch}
    {w : Fri.Point h → f.K} {b x q : Layer}

theorem Sent.pinned_accept (sent : a.Sent h [q,x,b] w z g)
    (sizes : a.Fits [q,x,b]) (code : w ∈ rs (a.domain.points h) (degree 0 h))
    (localOk : ∀ i, a.Holds (entries [q,x,b]) i (w i)) :
    Protocol.verify n (pinned b.commit.data a.test) (a.transcript z) g = (true,g) := by
  have ok := sent.accept rfl sizes code localOk
  have ends : z.all.getLast? = some b := by
    have eq := List.take_append_drop h z.layers
    rw [sent.drop] at eq
    rw [Proximity.Batch.all,← eq]
    rw [List.getLast?_cons,List.getLast?_append]
    rfl
  rw [transcript,verify_finish _ sent.ready] at ok ⊢
  simp only [pinned,List.getLast?_map,ends,Option.map_some,Layer.message,beq_self_eq_true,
    Bool.true_and]
  exact ok

theorem pinned_complete (a : Plan f n 3 h) (ready : Ready n g [q,x,b])
    (sizes : a.Fits [q,x,b]) (code : w ∈ rs (a.domain.points h) (degree 0 h))
    (localOk : ∀ i, a.Holds (entries [q,x,b]) i (w i)) :
    let out := a.prove [q,x,b] w g
    Protocol.verify n (pinned b.commit.data a.test) out.1 out.2 = (true,out.2) :=
  (a.sent h (le_refl _) w ready code).pinned_accept sizes code localOk

end Fri.Plan

namespace Circuit
variable {n c h k l s : Nat} (v : Circuit n c h k l s) {b a q : Layer} {label : Bits}
    {before : Board c h k} {after : Board c h l}
    {all : Words c h (k+l) s} {noise : Point h → Scalar c h}

def compressed (all : Words c h (k+l) s) (noise : Point h → Scalar c h) (d : Bits) :=
  Interleave.mix noise all (weight (FieldAt c h) d)

def check (label : Bits) : Test := pinned label v.plan.test

theorem finish {g : Oracle} (ready : Ready n g [q,a,b])
    (hb : Stored b before (scalarExtra n c h) label)
    (ha : Stored a after (scalarExtra n c h) [])
    (hq : Stored q (pack all noise) (mixExtra n c h (k+l) s) [])
    (orig : ∀ j, all (.inl j) = Fin.append before after j)
    (code : ∀ j, all j ∈ (grid c v.slots).code)
    (masked : noise ∈ (grid c v.slots).code)
    (ok : ∀ i t, (v.gates ((FieldAt c h).read b.reply)).check
      ((FieldAt c h).read a.reply) all i t) :
    let out := v.plan.prove [q,a,b] (compressed all noise q.reply) g
    Protocol.verify n (v.check label) out.1 out.2 = (true,out.2) := by
  have low := Interleave.mix_mem masked code (weight (FieldAt c h) q.reply)
  rw [Geometry.code c v.slots] at low
  have fits := v.fits hb.height ha.height hq.height
  obtain ⟨words,blind⟩ := assembled hb ha hq orig
  unfold check
  rw [← hb.tag]
  refine v.plan.pinned_complete ready fits low ?_
  intro i
  apply (v.holds (entry b) (entry a) (entry q) _ _).mpr
  refine ⟨⟨hb.width,ha.width,hq.width⟩,?_⟩
  unfold Local
  simp only [words,blind]
  exact ⟨rfl,ok i⟩

end Circuit
end Uxn.ZK.Proof.Universal

import ZKVM.Proof.Universal.Privacy.Setup

/-!
Relate both endpoints to the same comparison stage for every fresh
prefix. Freshness is only needed for the privacy proof.
-/
namespace Uxn.ZK.Proof.Universal.Privacy
open Geometry Protocol Proximity
open Uxn.ZK.Proof.Additive (board)

variable {n c h k l s : Nat}
    (v : Circuit n c h k l s) (t : Circuit.Witness c h k l)
    (r : Circuit.Randomness c h k l s) (label : Bits) (g : Oracle)

def realView (b : Stage) :=
  let f := FieldAt c h
  actual v (f.read b.first.reply) (f.read b.second.reply) b.third.reply t r

def fakeView (b : Stage) :=
  let f := FieldAt c h
  simulated v (f.read b.first.reply) (f.read b.second.reply) b.third.reply r

variable {v t r label g}

private theorem closing (v : Circuit n c h k l s) (b : Stage)
    (x : View c h (k+l) s) (salt : Salts h) :
    let u := row k l x salt
    v.plan.prove [b.proofLayer (u 2),b.auxLayer (u 1),b.baseLayer (u 0)] x.top
      ⟨b.state.tape,b.proofHistory n (u 0) (u 1) (u 2)⟩ =
      b.genuine v x salt := by
  intro u
  rw [Fri.Plan.prove,Uxn.ZK.Proof.View.run_bind]
  change (v.plan.transcript (b.run v x.top (full k l x salt)).1,
    (b.run v x.top (full k l x salt)).2) = _
  rfl

private theorem firstReal (v : Circuit n c h k l s) (t : Circuit.Witness c h k l)
    (r : Circuit.Randomness c h k l s) (b : Stage) (label : Bits) :
    Circuit.draft 0 (scalarExtra n c h) label (board (prepare t.before r.base)) (r.salt 0) =
      batch h 0 label (scalarExtra n c h) (row k l (realView v t r b) r.salt 0) := by
  rw [realView,← actual_base v ((FieldAt c h).read b.first.reply)
    ((FieldAt c h).read b.second.reply) b.third.reply t r]
  rfl

private theorem secondReal (v : Circuit n c h k l s) (t : Circuit.Witness c h k l)
    (r : Circuit.Randomness c h k l s) (b : Stage) :
    Circuit.draft 1 (scalarExtra n c h) []
        (board (prepare (t.after ((FieldAt c h).read b.first.reply)) r.aux)) (r.salt 1) =
      batch h 1 [] (scalarExtra n c h) (row k l (realView v t r b) r.salt 1) := by
  rw [realView,← actual_aux v ((FieldAt c h).read b.first.reply)
    ((FieldAt c h).read b.second.reply) b.third.reply t r]
  rfl

variable (v t r label g)

theorem real_eq (ok : Ready n g.table (setup n c h (k+l) s label g none) r.salt) :
    let b := setup n c h (k+l) s label g none
    v.prove label t r g = b.genuine v (realView v t r b) r.salt := by
  intro b
  let x := realView v t r b
  let u := row k l x r.salt
  have first := base_step _ _ _ _ _ _ _ _ ok (u 0) (row_encoded x r.salt 0)
  have second := aux_step _ _ _ _ _ _ _ _ ok (u 0) (u 1) (row_encoded x r.salt 1)
  have third := proof_step _ _ _ _ _ _ _ _ ok (u 0) (u 1) (u 2) (row_encoded x r.salt 2) (by simp)
  rw [Circuit.prove,Circuit.commitThen,firstReal v t r b label,first]
  change v.secondStage t r (b.baseLayer (u 0)) (prepare t.before r.base)
    (cursor g.tape (secondAt n c h) (b.baseHistory n (u 0))) = _
  have reply : (b.baseLayer (u 0)).reply = b.first.reply := rfl
  rw [Circuit.secondStage,Circuit.commitThen,reply,secondReal v t r b,second]
  change Circuit.commitThen n [b.auxLayer (u 1),b.baseLayer (u 0)]
    (batch h 2 [] (mixExtra n c h (k+l) s) (u 2))
    (fun q => v.plan.prove [q,b.auxLayer (u 1),b.baseLayer (u 0)]
      (Fri.buffer (Circuit.compressed x.columns x.mask q.reply)))
    (cursor g.tape (thirdAt n c h) (b.auxHistory n (u 0) (u 1))) = _
  simp only [issue] at third
  rw [Circuit.commitThen,third,Fri.buffer_eq]
  exact closing v b x r.salt

theorem fake_eq (d : Bits) (len : d.length = mixBits n c h (k+l) s)
    (ok : Ready n g.table (setup n c h (k+l) s label g (some d)) r.salt) :
    let b := setup n c h (k+l) s label g (some d)
    simulateWith v r label d g = b.genuine v (fakeView v r b) r.salt := by
  intro b
  let x := fakeView v r b
  let u := row k l x r.salt
  have first := base_step _ _ _ _ _ _ _ _ ok (u 0) (row_encoded x r.salt 0)
  have second := aux_step _ _ _ _ _ _ _ _ ok (u 0) (u 1) (row_encoded x r.salt 1)
  have third := proof_step _ _ _ _ _ _ _ _ ok (u 0) (u 1) (u 2) (row_encoded x r.salt 2)
    (by rintro d' hd; exact (Option.some.inj hd) ▸ len)
  change Circuit.commitThen n [] (batch h 0 label (scalarExtra n c h) (u 0))
    (fun p => Circuit.commitThen n [p] (batch h 1 [] (scalarExtra n c h) (u 1))
      (fun a => final v (r.salt 2) p a d (draw v r (blanks r)
        ((FieldAt c h).read p.reply) ((FieldAt c h).read a.reply) d))) g = _
  rw [Circuit.commitThen,first]
  dsimp only
  rw [Circuit.commitThen,second]
  dsimp only
  rw [draw_eq]
  change (do
    let q ← program n [b.auxLayer (u 1),b.baseLayer (u 0)]
      (batch h 2 [] (mixExtra n c h (k+l) s) (u 2)) d
    v.plan.prove [q,b.auxLayer (u 1),b.baseLayer (u 0)] x.top)
    (cursor g.tape (thirdAt n c h) (b.auxHistory n (u 0) (u 1))) = _
  simp only [issue] at third
  rw [Uxn.ZK.Proof.View.run_bind,third]
  exact closing v b x r.salt

end Uxn.ZK.Proof.Universal.Privacy

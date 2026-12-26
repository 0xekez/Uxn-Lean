import ZKVM.Proof.Universal.Streaming.Commit
import ZKVM.Proof.Universal.Wide.Compress

/-! After the base commitment the remaining prover touches its tree
only through the root. The challenges and all later commitments are
therefore available before any path needs a dense row. -/
namespace Uxn.ZK.Proof.Universal.Streaming
open RO Protocol Proximity Geometry Circuit Transform Uxn.ZK.Proof.Additive
variable {n c h k l s : Nat}

structure Stayed (b : Layer) (g : Journal.State) (z : Proximity.Batch × Journal.State) : Prop where
  last : z.1.layers.dropLast ++ [b] = z.1.layers
  extendsOracle : Extends g.oracle z.2.oracle

private theorem send_ext (n : Nat) (older : List Layer) (d : Draft) (g : Journal.State) :
    Extends g.oracle (Stream.send n older d g).2.oracle := by
  let a := Stream.build (3*n) d.id d.height d.rows g
  let b : Commit := ⟨d.data,a.1.root,d.extra⟩
  have first := ((Merkle.build_reads (3*n) d.id d.height d.rows).stable g.oracle).1
  rw [← Stream.build_eq _ _ _ _ g] at first
  have next := ((Block.digest_reads (b.width n) (Protocol.frame n b (older.map Layer.message))).stable
    a.2.oracle).1
  rw [← Stream.digest_eq _ _ a.2] at next
  exact first.trans next

private theorem stay_bind {b : Layer} {older : List Layer} {d : Draft}
    {next : Layer → Stream.Run Proximity.Batch} {g : Journal.State}
    (ok : ∀ l t, Stayed b t (next l t)) :
    Stayed b g ((Stream.send n older d >>= next) g) := by
  rw [bind_apply]
  let l := Stream.send n older d g
  exact ⟨(ok l.1 l.2).last,(send_ext n older d g).trans (ok l.1 l.2).extendsOracle⟩

private theorem emit_tail {f : Binary} (a : Fri.Plan f n 3 h) (j : Nat) (le : j ≤ h)
    (ls : List Layer) (b : Layer) (w : Fri.Point j → f.K) (g : Journal.State) :
    Stayed b g (a.emitWith (Stream.send n) j le (ls ++ [b]) w g) := by
  induction j generalizing g ls with
  | zero =>
    rw [Fri.Plan.emitWith,bind_apply,pure_apply]
    exact ⟨by simp,send_ext n (ls ++ [b]) (Fri.terminalWord f n h (ls ++ [b]).length w) g⟩
  | succ j ih =>
    rw [Fri.Plan.emitWith]
    apply stay_bind
    intro l t
    exact ih (Nat.le_of_succ_le le) (l::ls) _ t

/-- Auxiliary columns are narrow, and are opened at all shifted points.
Keep the full table for this commitment only. -/
def auxiliary (p : Setup c h) (y : Coefficients c h l) : Storage c h l :=
  Stripe.generate fun i =>
    let a := y[i.val]
    Table.build fun b =>
      let t := p.targets.get b
      wordInverse t.2 t.1 a.1 a.2

theorem auxiliary_eq (p : Setup c h) (y : Coefficients c h l) :
    auxiliary p y = dense p y := by
  simp only [auxiliary,dense,Stripe.generate_eq,wordInverse_eq]
  rfl

variable (v : Circuit n c h k l s) (r : Circuit.Randomness c h k l s)
  (p : Setup c h) (x : Coefficients c h k) (y : Coefficients c h l)

def last (b a : Layer) : Stream.Run Proximity.Batch :=
  let f := FieldAt c h
  let cells := join x y
  let result := outputs p (v.gates (f.read b.reply)) (f.read a.reply) cells r
  Stream.sendBoard n [a,b] 2 (mixExtra n c h (k+l) s) [] (commitBoard result) (r.salt 2) >>= fun q =>
    v.plan.emitWith (Stream.send n) (h+1) le_rfl [q,a,b] (compress p cells result q.reply).get

theorem last_tail (b a : Layer) (g : Journal.State) :
    Stayed b g (last v r p x y b a g) := by
  rw [last,Stream.sendBoard_eq]
  apply stay_bind
  intro q t
  exact emit_tail v.plan (h+1) le_rfl [q,a] b _ t

theorem last_eq (b a : Layer) (g : Journal.State) :
    let u := last v r p x y b a g
    (v.plan.transcript u.1,u.2) = Engine.lastRound v r p b a (dense p x) (dense p y) g := by
  simp only [last,outputs_eq,compress_eq,dense_join,commitBoard_eq (together (dense p x) (dense p y)),
    Engine.lastRound,Stream.close,bind_apply,pure_apply]

def later (b : Layer) (after : Scalar c h → PrivateRows c h l) : Stream.Run Proximity.Batch :=
  let alpha := (FieldAt c h).read b.reply
  let y := Engine.withAfter after alpha (fun a => coefficients p a r.aux)
  Stream.sendBoard n [b] 1 (scalarExtra n c h) [] (board (auxiliary p y)) (r.salt 1) >>= fun a =>
    last v r p x y b a

theorem later_tail (b : Layer) (after : Scalar c h → PrivateRows c h l) (g : Journal.State) :
    Stayed b g (later v r p x b after g) := by
  rw [later,Stream.sendBoard_eq]
  apply stay_bind
  intro a t
  exact last_tail v r p x _ b a t

private theorem finished_bind {f : Binary} {d : Nat} (plan : Fri.Plan f n 3 d)
    (first : Stream.Run Layer) (next : Layer → Stream.Run Proximity.Batch)
    (goal : Layer → Stream.Run Protocol.Transcript)
    (ok : ∀ a t, let u := next a t; (plan.transcript u.1,u.2) = goal a t) (g : Journal.State) :
    let u := (first >>= next) g
    (plan.transcript u.1,u.2) = (first >>= goal) g := by
  simp only [bind_apply]
  exact ok _ _

theorem later_eq (b : Layer) (after : Scalar c h → PrivateRows c h l) (g : Journal.State) :
    let u := later v r p x b after g
    (v.plan.transcript u.1,u.2) =
      let y := Engine.withAfter after ((FieldAt c h).read b.reply) (fun a => Engine.encode p a r.aux)
      (Stream.sendBoard n [b] 1 (scalarExtra n c h) [] (board y) (r.salt 1) >>= fun a =>
        Engine.lastRound v r p b a (dense p x) y) g := by
  let a := (FieldAt c h).read b.reply
  let y := Engine.withAfter after a (fun t => coefficients p t r.aux)
  have eq : Engine.withAfter after a (fun t => Engine.encode p t r.aux) = dense p y := by
    simp only [y,Engine.withAfter,dense_eq]
  unfold a at eq
  simp only [later,auxiliary_eq,eq]
  apply finished_bind
  exact fun a t => last_eq v r p x y b a t

end Uxn.ZK.Proof.Universal.Streaming

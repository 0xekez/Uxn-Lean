import ZKVM.Proof.Universal.Scale.Send
import ZKVM.Proof.Universal.Streaming

/-! Run the same FRI rounds against a compact oracle. Agreement includes
the complete final oracle table, not just the commitments. -/
namespace Uxn.ZK.Proof.Universal.Scale
open RO Protocol Proximity Geometry Circuit Transform Streaming Uxn.ZK.Proof.Additive
variable {S : Type} (db : Store S) {n c h k l s : Nat}

variable {α β : Type}

def Agree (a : StateM S α) (b : Stream.Run α) :=
  ∀ (u : S) (g : Journal.State), db.oracle u = g.oracle →
    ((a u).1, db.oracle (a u).2) = ((b g).1,(b g).2.oracle)

theorem bridge {a : StateM S α} {b : Stream.Run α} {d : Read α}
    (e : Same db a d) (e' : Stream.Same b d) : Agree db a b := by
  intro u g eq
  rw [e,e',eq]

theorem Agree.bind {db : Store S} {a : StateM S α} {b : Stream.Run α}
    {w : α → StateM S β} {q : α → Stream.Run β} (ok : Agree db a b)
    (next : ∀ x, Agree db (w x) (q x)) : Agree db (a >>= w) (b >>= q) := by
  intro u g eq
  obtain ⟨v,t⟩ := Prod.mk.inj (ok u g eq)
  simp only [then_eq,v]
  exact next _ _ _ t

theorem board_agree (n : Nat) (ls : List Layer) (id extra : Nat) (label : Bits)
    (v : Board c h k) (salt : Point h → Bits) :
    Agree db (sendBoard db n ls id extra label v salt)
      (Stream.sendBoard n ls id extra label v salt) := by
  rw [Stream.sendBoard_eq]
  exact bridge db (board_eq db _ _ _ _ _ _ _) (Stream.send_eq _ _ _)

variable (v : Circuit n c h k l s) (r : Circuit.Randomness c h k l s)
  (p : Setup c h) (x : Coefficients c h k) (y : Coefficients c h l)

def last (b a : Layer) : StateM S Proximity.Batch :=
  let f := FieldAt c h
  let cells := join x y
  let result := outputs p (v.gates (f.read b.reply)) (f.read a.reply) cells r
  sendBoard db n [a,b] 2 (mixExtra n c h (k+l) s) [] (commitBoard result) (r.salt 2) >>= fun q =>
    v.plan.emitWith (send db n) (h+1) le_rfl [q,a,b] (compress p cells result q.reply).get

def later (b : Layer) (after : Scalar c h → PrivateRows c h l) : StateM S Proximity.Batch :=
  let alpha := (FieldAt c h).read b.reply
  let y := Engine.withAfter after alpha (fun a => coefficients p a r.aux)
  sendBoard db n [b] 1 (scalarExtra n c h) [] (board (auxiliary p y)) (r.salt 1) >>= fun a =>
    last db v r p x y b a


theorem later_agree (b : Layer) (after : Scalar c h → PrivateRows c h l) :
    Agree db (later db v r p x b after) (Streaming.later v r p x b after) := by
  unfold later Streaming.later
  apply (board_agree db _ _ _ _ _ _ _).bind
  intro a
  unfold last Streaming.last
  apply (board_agree db _ _ _ _ _ _ _).bind
  intro q
  exact bridge db (v.plan.emit_refines (send_eq db n) _ _ _ _)
    (v.plan.emit_refines (Stream.send_eq n) _ _ _ _)

end Uxn.ZK.Proof.Universal.Scale

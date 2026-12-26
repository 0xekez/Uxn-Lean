import ZKVM.Proof.Universal.Scale.Finish

/-! The prover with compact trees and deferred openings refines the
original streaming prover on every input and oracle. -/
namespace Uxn.ZK.Proof.Universal.Scale
open RO Protocol Proximity Geometry Circuit Transform Streaming Uxn.ZK.Proof.Additive
variable {S : Type} (db : Store S) {n c h k l s : Nat}

open private Streaming.runFrom Streaming.runFrom_eq Streaming.follow
  from ZKVM.Proof.Universal.Streaming

variable (p : Setup c h) (x : Coefficients c h k) (b : Streaming.Commitment (h+4))
  (tag : Bits) (v : Circuit n c h k l s) (r : Circuit.Randomness c h k l s)

private theorem complete_eq (after : Scalar c h → PrivateRows c h l) (u : S)
    (ok : StableAt p x b (r.salt 0) n (db.oracle u)) :
    let layer := base p x b (r.salt 0) tag (scalarExtra n c h)
    let a := complete db p x b tag v r after u ok
    let z := later db v r p x layer after u
    (a.1.expand,db.oracle a.2) = (v.plan.transcript z.1,db.oracle z.2) := by
  dsimp only [complete]
  apply finish_eq
  exact (tail db p x v r _ after u).1

private theorem initial_agree (u : S) (g : Journal.State) (eq : db.oracle u = g.oracle) :
    let e := scalarExtra n c h
    let z := initial db p x (r.salt 0) n e tag u
    let q := Stream.sendBoard n [] 0 e tag (board (dense p x)) (r.salt 0) g
    (base p x z.1 (r.salt 0) tag e,db.oracle z.2) = (q.1,q.2.oracle) := by
  dsimp only
  rw [base_eq,initial_eq,Stream.sendBoard_eq,Stream.send_eq,eq]

private theorem runFrom_eq (after : Scalar c h → PrivateRows c h l) (u : S) (g : Journal.State)
    (eq : db.oracle u = g.oracle) :
    let z := runFrom db p x tag v r after u
    (z.1.expand,db.oracle z.2) = Streaming.observe (Streaming.runFrom v r p x tag after g) := by
  obtain ⟨layer,state⟩ := Prod.mk.inj (initial_agree (n := n) db p x tag r u g eq)
  rw [Streaming.runFrom_eq]
  simp only [runFrom,complete_eq,Streaming.follow,Streaming.observe,layer]
  let q := Stream.sendBoard n [] 0 (scalarExtra n c h) tag (board (dense p x)) (r.salt 0) g
  obtain ⟨a,b⟩ := Prod.mk.inj (later_agree db v r p x q.1 after _ _ state)
  rw [a,b]

theorem run_eq (t : Witness c h k l) (u : S) (g : Journal.State) (eq : db.oracle u = g.oracle) :
    let z := run db tag v r t u
    (z.1.expand,db.oracle z.2) = Streaming.observe (Streaming.run v r tag t g) :=
  runFrom_eq db (Engine.plan c h) (coefficients (Engine.plan c h) t.before r.base) tag v r t.after u g eq

end Uxn.ZK.Proof.Universal.Scale

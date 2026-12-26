import ZKVM.Proof.Universal.Issue.Close

/-! Compile a complete scalar FRI proof after the three application
messages. The folding and opening machines are common to proving and
simulation. -/
namespace Uxn.ZK.Proof.Universal.Issue
open Compute Uxn.ZK.Proof.Stream Protocol Proximity Geometry

variable {I : Type} {e : Source I} {u : Env I} {p : I → Job} {j : I → Nat}

theorem complete (x : (i : I) → State (p i) (j i)) (mode : Cost.Access)
    (d : Inputs e u p) (idx : Counter e j) (input : Stream.Produces e (fun i => (x i).bits)) :
    Calls e mode (fun i => (x i).g) (fun i => Code.bits (Serial.encode (p i).label
      ((p i).circuit.plan.transcript (x i).done.1))) (fun i => (x i).done.2) := by
  refine (issue x mode d idx input).bind ?_
  intro J a f link result
  exact close (z := fun i => (x (f i)).done.1) mode (d.pull link)
    (fun i => (x (f i)).valid.1) (fun i => (x (f i)).valid.2) result

private theorem prove_eq (p : Job) (ls : List Layer) (w : Point p.h → p.f.K) (g : Oracle) :
    p.circuit.plan.prove ls w g =
      let z := p.circuit.plan.emit (p.h+1) le_rfl ls w g
      (p.circuit.plan.transcript z.1,z.2) := by
  simp only [Fri.Plan.prove,bind,StateT.bind,pure,StateT.pure]
  generalize p.circuit.plan.emit (p.h+1) le_rfl ls w g = z
  cases z
  rfl

theorem prove {ls : I → List Layer} {w : (i : I) → Point (p i).h → (p i).f.K}
    (mode : Cost.Access) (g : I → Oracle) (d : Inputs e u p)
    (valid : ∀ i, (p i).Valid (ls i) (g i)) (len : ∀ i, (ls i).length = 3)
    (log : Stream.Produces e (fun i => Rounds.log (p i).label (ls i)))
    (top : Batch.Column e (fun i => (p i).f) w) :
    Drawing.Issued e mode g (fun i => (p i).label)
      (fun i => (p i).circuit.plan.prove (ls i) (w i) (g i)) := by
  let start := fun i =>
    (⟨ls i,g i,w i,valid i,le_rfl,by rw [len]⟩ : State (p i) ((p i).h+1))
  have work := complete start mode d (d.shape.params.counter d.shape.height.succ)
    (log.pair top.data)
  simpa only [Drawing.Issued,prove_eq,start,State.done] using work

end Uxn.ZK.Proof.Universal.Issue

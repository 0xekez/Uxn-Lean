import ZKVM.Proof.Universal.Issue.Fold

/-! Read the constant terminal at the zero address and retain the
sampling reply. Iteration is over the number of fold rounds. -/
namespace Uxn.ZK.Proof.Universal.Issue
open Compute Uxn.ZK.Proof.Stream Protocol Proximity Geometry Arithmetic

variable {I : Type} {e : Source I} {u : Env I} {p : I → Job} {j : I → Nat}

private theorem first {f : I → Binary} {v : (i : I) → Fri.Point 0 → (f i).K}
    (w : Batch.Column e f v) :
    Stream.Produces e (fun i => (f i).write (v i (fun _ => false))) := by
  let z : Fin (Batch.order 3).length := ⟨0,by rw [Batch.length]; decide⟩
  have eq : (Batch.order 3).get z = fun _ => false := by
    funext i
    simp only [z,Batch.order,List.get_ofFn,Routing.bits]
    exact Nat.zero_testBit _
  have item := Stream.Produces.get (xs := fun _ => Batch.order 3)
    (enc := fun i => Batch.record (fun x => (f i).write (v i x))) w.data (fun _ => z)
    (Counter.const e 0)
  exact item.second.congr fun i => congrArg (fun x => (f i).write (v i x)) eq

theorem last (x : (i : I) → State (p i) 0) (mode : Cost.Access) (d : Inputs e u p)
    (input : Stream.Produces e (fun i => (x i).bits)) :
    Calls e mode (fun i => (x i).g) (fun i => Rounds.result (p i).label (x i).done.1)
      (fun i => (x i).done.2) := by
  have idx := Counter.const e 0
  have value := first (column (x := x) d idx input)
  have compact := d.label.compact value ((d.shape.params.counter d.shape.ready.width).poly.mono
    (fun i => (Binary.write_length ..).le))
  have layer : Prepared e (fun i => (p i).label) (fun i => (x i).ls) (fun i => (x i).last) :=
    ⟨layerId x d idx,Batch.Table.empty idx (Fits.const 1),value,
      d.shape.params.counter d.sample,compact,input.first⟩
  have call := layer.commit mode (fun i => (x i).g) (d.shape.params.counter d.shape.security)
  refine call.map ?_
  intro J a f link reply
  exact reply.first.pair reply.second.second

theorem issue (x : (i : I) → State (p i) (j i)) (mode : Cost.Access) (d : Inputs e u p)
    (idx : Counter e j) (input : Stream.Produces e (fun i => (x i).bits)) :
    Calls e mode (fun i => (x i).g) (fun i => Rounds.result (p i).label (x i).done.1)
      (fun i => (x i).done.2) := by
  let y := fun i => (x i).atLevel 0 (Nat.zero_le _)
  have loop : Calls e mode (fun i => ((x i).atLevel (j i) le_rfl).g)
      (fun i => (y i).bits) (fun i => (y i).g) := by
    refine Calls.down idx (fun i k h => ((x i).atLevel k h).bits)
      (fun i k h => ((x i).atLevel k h).g) (input.congr (by simp [State.start]))
      ⟨_,d.space,fun _ _ _ => State.size _⟩ ?_
    intro J a f k link pos lt prev
    have one := fold (fun t => (x (f t)).atLevel (k t+1) (lt t)) mode (d.pull link) pos prev
    exact one.congr (fun t => by rw [State.step _ (lt t)]) (fun t => by rw [State.step _ (lt t)])
  simp only [State.start] at loop
  refine loop.bind ?_
  intro J a f link state
  have final := last (fun t => y (f t)) mode (d.pull link) state
  exact final.congr (fun _ => by simp only [y,State.invariant])
    (fun _ => by simp only [y,State.invariant])

end Uxn.ZK.Proof.Universal.Issue

import ZKVM.Proof.Universal.Issue.Queries

/-! Close the scalar transcript by reopening each requested path
from the archived leaves. Rebuilding leaves the shared oracle fixed.
The encoded transcript fits a short (polynomial size) work tape. -/
namespace Uxn.ZK.Proof.Universal.Issue
open Compute Uxn.ZK.Proof.Stream Protocol Proximity Geometry Openings
open private Openings.packet_bits from ZKVM.Proof.Openings.Finish

def picks (p : Job) := 4*p.n*((p.h+1)*2+(p.s+3))

theorem pathCount (p : Job) {j : Nat} (le : j ≤ p.h+1) (x : Fri.Point j) :
    (p.circuit.plan.siblings j le x).length = j*2 := by
  rw [← path_eq p le x]
  simp only [List.length_flatMap,pathAt,pairAt,List.length_cons,List.length_nil,
    List.map_const',List.sum_replicate_nat,List.length_finRange]

theorem requestCount (p : Job) (ms : Prefix) (reply : Bits) :
    (p.circuit.plan.requests ms reply).length = picks p := by
  have len (old : Prefix) (x : Point p.h) : (p.circuit.plan.query old x).length =
      (p.h+1)*2+(p.s+3) := by
    rw [Fri.Plan.query,List.length_append,pathCount,List.length_map]
    simp only [Circuit.plan,Circuit.ask,List.length_cons,List.length_ofFn]
  simp only [Fri.Plan.requests,List.length_flatMap,len,List.map_const',List.sum_replicate_nat,
    List.length_finRange,picks]

variable {I : Type} {e : Source I} {u : Env I} {p : I → Job} {g : I → Oracle}
    {z : I → Proximity.Batch}

theorem archive (d : Inputs e u p)
    (data : Stream.Produces e (fun i => Rounds.result (p i).label (z i)))
    (valid : ∀ i, (p i).Valid (z i).all (g i))
    (len : ∀ i, (z i).all.length = (p i).h+5) :
    Archive e (fun i => (p i).n) g (fun i => (z i).all) := by
  have q := d.shape.params
  have count := (q.counter d.shape.dim.succ).poly.mono (fun i => (len i).le)
  refine ⟨q.counter d.shape.security,⟨count,data.second.first⟩,data.second.second.first,?_,
    fun i _ mem => (valid i _ mem).2⟩
  refine ⟨_,(q.counter (d.depth.add d.leaf)).poly,?_⟩
  intro i l mem
  have ok := (valid i l mem).1
  exact ⟨ok.id.trans (Nat.le_add_right ..),ok.height.trans (Nat.le_add_right ..),
    fun x => (ok.leaves x).trans (Nat.le_add_left ..)⟩

theorem finish (mode : Cost.Access) (d : Inputs e u p)
    (book : Archive e (fun i => (p i).n) g (fun i => (z i).all))
    (data : Stream.Produces e (fun i => Rounds.result (p i).label (z i)))
    (reply : Computes u (fun i => (z i).final.reply)) :
    Calls e mode g (fun i => (Serial.transcript (p i).label).put
      ((p i).circuit.plan.transcript (z i))) g := by
  have first : Stream.Produces e (fun i => (Serial.commit (p i).label).many.put
      ((z i).all.map Layer.commit)) := by
    refine (book.count.code.append data.second.second.second).congr fun i => ?_
    change Code.bits (z i).all.length ++ Rounds.commits _ _ = Code.listBits _ _
    simp [Code.listBits,Rounds.commits,List.flatMap_map]
  have all := requests mode d book (fun i => (z i).messages) reply
  unfold Outputs at all
  exact all.map fun _ link r => (first.pull link).append (Openings.packet_bits r)

theorem bound (d : Inputs e u p) :
    Poly e.scale (fun i => (p i).cap.bits (p i).n ((p i).h+5) (picks (p i))) := by
  have q := d.shape.params
  have n := (q.counter d.shape.security).poly
  have h := (q.counter d.shape.height).poly
  have s := (q.counter d.shape.shifts).poly
  have depth := (q.counter d.depth).poly
  have leaf := (q.counter d.leaf).poly
  have extra := (q.counter d.extra).poly
  have data := (q.counter d.data).poly
  have id : Poly e.scale (fun i => (p i).cap.id) := depth
  unfold Size.Cap.bits Size.Cap.header Size.Cap.opening picks
  with_reducible
    repeat' first | assumption | apply Poly.const | apply Poly.add | apply Poly.mul | apply Poly.chunkCost

theorem close (mode : Cost.Access) (d : Inputs e u p)
    (valid : ∀ i, (p i).Valid (z i).all (g i)) (len : ∀ i, (z i).all.length = (p i).h+5)
    (data : Stream.Produces e (fun i => Rounds.result (p i).label (z i))) :
    Calls e mode g (fun i => Code.bits (Serial.encode (p i).label
      ((p i).circuit.plan.transcript (z i)))) g := by
  have book := archive d data valid len
  have max := d.shape.saltWidth.add d.extra
  have short := (d.shape.params.counter max).poly.mono
    (g := fun i => (z i).final.reply.length) (fun i => (valid i (z i).final (.head _)).1.reply)
  obtain ⟨_,r,key,reply⟩ := d.shape.params.extend data.first short
  apply transmit (finish (z := z) mode (d.change r key) book data reply)
  refine (bound d).mono ?_
  intro i
  exact Size.Cap.finish (c := (p i).cap) (fun _ mem => (valid i _ mem).1.toFits)
    (len i).le _ ((List.length_filterMap_le ..).trans (requestCount (p i) _ _).le)

end Uxn.ZK.Proof.Universal.Issue

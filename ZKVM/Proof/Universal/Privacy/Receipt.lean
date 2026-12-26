import ZKVM.Proof.Universal.Privacy.Stage

/-!
The receipt uses the three private tree payloads only at the sampled
points and, for the two trace trees, at their prescribed translations.
All sibling digests on those paths are already fixed by the stage.
-/
namespace Uxn.ZK.Proof.Universal.Privacy
open Geometry Proximity Protocol
open Uxn.ZK.Proof.View (Agree Paired path_eq)
open private packet pick_eq from ZKVM.Proof.View.Packets

variable {n c h k l s : Nat} {P : Bits → Prop}

def Seen (v : Circuit n c h k l s) (q : FriSupport.Queries n 0 (h+1))
    (i : Fin 3) (x : Point h) :=
  if i = 2 then x ∈ sampled q else x ∈ window c v.slots (sampled q)

def Covered (v : Circuit n c h k l s) (q : FriSupport.Queries n 0 (h+1))
    (u w : Banks h) := ∀ i x, Seen v q i x → u i x = w i x

private theorem sibling_le {f : Binary} {m : Nat} (a : Fri.Plan f n 3 m)
    (j : Nat) (le : j ≤ m) (i : Fri.Point j) (z : Address)
    (hit : z ∈ a.siblings j le i) : z.position ≤ j := by
  induction j with
  | zero => simp [Fri.Plan.siblings] at hit
  | succ j ih =>
    rw [Fri.Plan.siblings] at hit
    rcases List.mem_cons.mp hit with rfl|more
    · exact le_rfl
    rcases List.mem_cons.mp more with rfl|rest
    · exact le_rfl
    exact Nat.le.step (ih _ _ rest)

private theorem packet_eq (r : Round) (id p : Nat) {x : Point h}
    {u w : PartialRows h} (eq : u x = w x) :
    packet (Circuit.addr p x) (r.layer id u) =
    packet (Circuit.addr p x) (r.layer id w) := by
  have resizeX : resize (h+4) x = x := resize_same _
  simp only [packet,Circuit.addr,Round.layer,resizeX]
  rw [path_eq r.tags (row := fun i => (u i).getD []) (other := fun i => (w i).getD [])
    0 x (by rw [eq])]

namespace Stage
variable (b : Stage) (v : Circuit n c h k l s) {u w : Banks h}

private theorem older_eq {q : FriSupport.Queries n 0 (h+1)} (cover : Covered v q u w)
    (x : Point h) (hit : x ∈ sampled q) (z : Address) (mem : z ∈ v.ask x) :
    let a := Fri.shift (h+1+1) z
    (b.older u)[z.position]?.map (packet a) = (b.older w)[z.position]?.map (packet a) := by
  have base (i : Point h) (yes : i ∈ window c v.slots (sampled q)) :=
    congrArg some (packet_eq b.first 0 (h+1+1+2) (cover 0 i (by simpa [Seen] using yes)))
  have aux (i : Point h) (yes : i ∈ window c v.slots (sampled q)) :=
    congrArg some (packet_eq b.second 1 (h+1+1+1) (cover 1 i (by simpa [Seen] using yes)))
  simp only [Circuit.ask,List.mem_cons,List.mem_ofFn] at mem
  rcases mem with rfl|rfl|rfl|⟨j,rfl⟩
  · exact base x (current c v.slots hit)
  · exact aux x (current c v.slots hit)
  · exact congrArg some (packet_eq b.third 2 (h+1+1) (cover 2 x (by simpa [Seen] using hit)))
  · exact aux _ (shifted c v.slots hit j)

private theorem receipt {left right : Proximity.Batch} {g g' : Oracle}
    (same : Paired P (h+1) (b.older u) (b.older w) (left,g) (right,g'))
    (cover : Covered v (FriSupport.draw n 0 (h+1) left.final.reply) u w) :
    v.plan.transcript left = v.plan.transcript right := by
  obtain ⟨_,eq,ls,len,l,r⟩ := same
  change left.final = right.final at eq
  change left.layers = _ at l
  change right.layers = _ at r
  have ml : left.messages = right.messages := by
    simp only [Proximity.Batch.messages,l,r,List.map_append,older,List.map_cons,List.map_nil,
      Round.common]
  have la : left.all = (left.final::ls) ++ b.older u := by rw [Proximity.Batch.all,l]; rfl
  have ra : right.all = (left.final::ls) ++ b.older w := by rw [Proximity.Batch.all,r,eq]; rfl
  have comm (r : Round) (id : Nat) (x : PartialRows h) :
      (r.layer id x).commit = (r.msg h).commit := congrArg Message.commit (r.common id x)
  have commits : (b.older u).map Layer.commit = (b.older w).map Layer.commit := by
    simp only [older,List.map_cons,List.map_nil,comm]
  rw [Fri.Plan.transcript,Fri.Plan.transcript,la,ra,← eq,← ml]
  simp only [finish,List.map_append,commits,List.map_filterMap]
  apply congrArg (Transcript.mk _)
  apply List.filterMap_congr
  intro z hit
  rw [pick_eq,pick_eq,List.getElem?_append,List.getElem?_append,List.length_cons,len]
  split
  · rfl
  next expired =>
    obtain ⟨i,_,localHit⟩ := List.mem_flatMap.mp hit
    rcases List.mem_append.mp localHit with sibling|earlier
    · exact (expired (Nat.lt_succ_of_le (sibling_le _ _ _ _ _ sibling))).elim
    · obtain ⟨a,mem,rfl⟩ := List.mem_map.mp earlier
      have pos : (Fri.shift (h+1+1) a).position - (h+1+1) = a.position :=
        Nat.add_sub_cancel_left _ _
      rw [pos]
      exact b.older_eq v cover _ (sample_hit _ i) a mem

private theorem receipt_pair {left right : Proximity.Batch × Oracle}
    (same : Paired P (h+1) (b.older u) (b.older w) left right)
    (cover : Covered v (FriSupport.draw n 0 (h+1) left.1.final.reply) u w) :
    v.plan.transcript left.1 = v.plan.transcript right.1 ∧ Agree P left.2 right.2 := by
  obtain ⟨x,g⟩ := left
  obtain ⟨y,g'⟩ := right
  exact ⟨b.receipt v same cover,same.1⟩

theorem equal (top : Point h → Scalar c h) (avoid : Earlier P) (diff : Diff n P u w)
    (cover : Covered v (b.schedule v top) u w) :
    (b.output v top u).1 = (b.output v top w).1 ∧
      Agree P (b.output v top u).2 (b.output v top w).2 := by
  have pair := b.relate v top avoid diff
  simp only [output]
  refine b.receipt_pair v pair ?_
  rw [b.reply]
  exact cover

end Stage
end Uxn.ZK.Proof.Universal.Privacy

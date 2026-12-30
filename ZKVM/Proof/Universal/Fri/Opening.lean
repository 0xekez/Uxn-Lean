import ZKVM.Proof.Proximity.Pick
import ZKVM.Proof.Universal.Fri.Test

/-!
Every sibling query names a layer of the matching depth. The caller
supplies the corresponding shape fact for its own older layers. These
two facts are sufficient to deliver all requested rows, in any order.
-/
namespace Uxn.ZK.Proof.Universal.Fri
open Proximity Protocol

variable {f : Binary} {n p h : Nat}

def Sized (ls : List Layer) (qs : List Address) :=
  ∀ a ∈ qs, ∃ l, ls[a.position]? = some l ∧ l.height = a.height

theorem delivered {qs : List Address} {ls : List Layer} (sized : Sized ls qs) :
    Covered (openings (answers ls qs)) qs := by
  intro a mem
  obtain ⟨l,found,depth⟩ := sized a mem
  exact Proximity.delivered mem found depth

def entries (ls : List Layer) := ls.map entry

theorem messages (ls : List Layer) :
    (entries ls).map Protocol.Entry.message = ls.map Layer.message := by
  rw [entries,List.map_map]
  rfl

theorem entries_drop (ls : List Layer) (k : Nat) :
    (entries ls).drop k = entries (ls.drop k) :=
  (List.map_drop ..).symm

theorem answers_valid (ls : List Layer) (qs : List Address) :
    ∀ x ∈ answers ls qs, Answer.Valid (entries ls) x := by
  intro a mem
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp mem
  exact answer_valid q

namespace Plan
variable (a : Plan f n p h) {ls older : List Layer}

def Fits (older : List Layer) :=
  ∀ i, Sized older (a.ask (older.map Layer.message) i)

private theorem sized_sibling (last : Layer) (depths : Depths 0 h ls)
    (j : Nat) (le : j ≤ h) (i : Point j) :
    Sized (last::ls) (a.siblings j le i) := by
  induction j with
  | zero => simp [Sized,siblings]
  | succ j ih =>
    obtain ⟨l,found,height⟩ := depths j le
    intro q mem
    rw [siblings] at mem
    rcases List.mem_cons.mp mem with rfl|more
    · exact ⟨l,found,height⟩
    rcases List.mem_cons.mp more with rfl|rest
    · exact ⟨l,found,height⟩
    exact ih (Nat.le_of_succ_le le) _ _ rest

theorem sized (last : Layer) (depths : Depths 0 h ls) (drop : ls.drop h = older)
    (sizes : a.Fits older) :
    Sized (last::ls) (a.requests (ls.map Layer.message) last.reply) := by
  intro q mem
  obtain ⟨k,_,hit⟩ := List.mem_flatMap.mp mem
  simp only [query,← List.map_drop,drop,List.mem_append,List.mem_map] at hit
  rcases hit with sibling|⟨r,localHit,rfl⟩
  · exact a.sized_sibling last depths _ (le_refl _) _ _ sibling
  · obtain ⟨l,found,depth⟩ := sizes _ _ localHit
    refine ⟨l,?_,depth⟩
    rw [← drop,List.getElem?_drop] at found
    change (last::ls)[h+1+r.position]? = _
    rw [Nat.add_right_comm,List.getElem?_cons_succ]
    exact found

theorem complete {e : Protocol.Entry} {xs : Entries} {as : List Answer}
    (shape : Layout n p h (xs.map Protocol.Entry.message))
    (width : e.message.commit.extra = FriSupport.extra n 0 h)
    (ok : ∀ x ∈ as, Answer.Valid (e::xs) x)
    (enough : Covered (openings as) (a.requests (xs.map Protocol.Entry.message) e.message.reply))
    (code : words f xs e.message.commit h ∈ rs (a.domain.points h) (degree 0 h))
    (folded : ∀ j (lt : j < h), (a.domain.project j lt).fold
      (words f xs e.message.commit (j+1)) (scalars f (xs.map Protocol.Entry.message) j) =
        words f xs e.message.commit j)
    (localOk : ∀ i, a.Holds (xs.drop h) i (words f xs e.message.commit h i)) :
    a.test ((e::xs).map Protocol.Entry.message) as = true := by
  have paths := (FriSupport.complete _ _ _ code folded).2
  exact (a.test_iff ok).mpr ⟨⟨width,shape⟩,enough,fun _ => ⟨paths _,localOk _⟩⟩

end Plan
end Uxn.ZK.Proof.Universal.Fri

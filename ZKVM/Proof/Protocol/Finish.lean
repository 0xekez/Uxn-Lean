import ZKVM.Proof.Protocol.Send

/-!
Open any requested rows after all challenges have been answered.
Honest verification gives exactly the result of running the algebraic
test directly on those rows, without any fresh oracle calls.
-/
namespace Uxn.ZK.Proof.Protocol
open RO

structure Pick (ls : List Layer) where
  position : Fin ls.length
  index : Merkle.Index ls[position].height

variable {ls : List Layer} {n : Nat} {h : Oracle}

def Pick.packet (p : Pick ls) : Packet :=
  let l := ls[p.position]
  ⟨⟨p.position.val,l.height,l.id,p.index⟩,l.tree.path p.index⟩

def finish (ls : List Layer) (ps : List (Pick ls)) : Transcript :=
  ⟨ls.map Layer.commit,ps.map Pick.packet⟩

theorem Pick.check (p : Pick ls) (r : Ready n h ls) :
    p.packet.check n (ls.map Layer.commit) h = (true,h) := by
  have eq : (ls.map Layer.commit)[p.position.val]? = some ls[p.position].commit := by
    rw [List.getElem?_map,List.getElem?_eq_getElem p.position.isLt]
    rfl
  have accepted := r.2 ls[p.position] (List.getElem_mem _) p.index
  unfold Packet.check packet
  dsimp only
  rw [eq]
  change ((Merkle.walk _ _ _ _ h).1 == ls[p.position].commit.root,
    (Merkle.walk _ _ _ _ h).2) = _
  rw [accepted]
  simp [Layer.commit]

theorem checkAll_finish (r : Ready n h ls) (ps : List (Pick ls)) :
    checkAll n (ls.map Layer.commit) (ps.map Pick.packet) h = (true,h) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons,checkAll]
    simp only [bind,StateT.bind,pure,StateT.pure,p.check r,ih]
    rfl

theorem verify_finish (test : Test) (r : Ready n h ls) (ps : List (Pick ls)) :
    verify n test (finish ls ps) h =
      (test (ls.map Layer.message) (ps.map fun p => p.packet.answer),h) := by
  simp only [verify,finish,bind,StateT.bind,pure,StateT.pure,r.1,checkAll_finish r,List.map_map]
  rfl

end Uxn.ZK.Proof.Protocol

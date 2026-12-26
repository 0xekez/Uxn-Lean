import ZKVM.Proof.Protocol.Replay
import ZKVM.Proof.Protocol.View

/-!
A verifier receives a list of requested coordinates and authentication
paths. It checks each against its own root. Only the coordinates and
leaf data are passed to the algebraic test, which must enforce the
query schedule. Position zero denotes the most recent message.
-/
namespace Uxn.ZK.Proof.Protocol
open RO

structure Query where
  position : Nat
  height : Nat
  tree : Nat
  index : Merkle.Index height

structure Packet extends Query where
  path : Merkle.Path height

structure Answer extends Query where
  data : Bits

def Packet.answer (p : Packet) : Answer := ⟨p.toQuery,p.path.data⟩

def Answer.Valid (xs : List Entry) (a : Answer) :=
  ∃ e, xs[a.position]? = some e ∧ e.rows a.index = a.data

def Packet.check (n : Nat) (cs : List Commit) (p : Packet) : Read Bool := do
  let some c := cs[p.position]? | return false
  return (← Merkle.walk (3*n) p.tree p.index p.path) == c.root

def Packet.calls (n : Nat) (p : Packet) := (p.height+1)*(3*n)

def Packet.Known (n : Nat) (cs : List Commit) (g : History) (p : Packet) :=
  ∃ c, cs[p.position]? = some c ∧ Merkle.Supported g (3*n) p.tree p.index p.path c.root

variable {n : Nat} {p : Packet} {cs : List Commit} {a b : Oracle}

theorem Packet.reads (n : Nat) (cs : List Commit) (p : Packet) :
    Reads (p.calls n) (p.check n cs) := by
  unfold check
  split
  · exact (Merkle.walk_reads _ _ _ _).bind fun _ => .result _ 0
  · exact .result false _

theorem Packet.known (ok : (p.check n cs a).1 = true) :
    Known n cs (p.check n cs a).2.table p := by
  unfold check at ok ⊢
  cases eq : cs[p.position]? with
  | none => rw [eq] at ok; contradiction
  | some c =>
    rw [eq] at ok
    have matchRoot : (Merkle.walk (3*n) p.tree p.index p.path a).1 = c.root :=
      beq_iff_eq.mp ok
    exact ⟨c,eq,matchRoot ▸ Merkle.supported (3*n) p.tree p.index p.path a⟩

theorem Packet.Known.extend (hp : Known n cs a.table p) (ext : Extends a b) :
    Known n cs b.table p := by
  obtain ⟨c,loc,seen⟩ := hp
  exact ⟨c,loc,seen.extend ext⟩

theorem view_messages (n : Nat) (g : History) (ms : Prefix) :
    (view n g ms).map Entry.message = ms := by
  induction ms generalizing g with
  | nil => rfl
  | cons m ms ih => rw [view,List.map_cons,ih]

theorem Packet.Known.valid {g : History} {ms : Prefix} (hp : Known n cs g p)
    (same : ms.map Message.commit = cs) (cells : ∀ e ∈ view n g ms, Opens n g e) :
    p.answer.Valid (view n g ms) := by
  obtain ⟨c,loc,seen⟩ := hp
  have eq : (view n g ms).map (fun e => e.message.commit) = cs := by
    have both := (congrArg (List.map Message.commit) (view_messages n g ms)).trans same
    rw [List.map_map] at both
    exact both
  rw [← eq,List.getElem?_map] at loc
  obtain ⟨e,he,rfl⟩ := Option.map_eq_some_iff.mp loc
  exact ⟨e,he,cells e (List.mem_of_getElem? he) seen⟩

end Uxn.ZK.Proof.Protocol

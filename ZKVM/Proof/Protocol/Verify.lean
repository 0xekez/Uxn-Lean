import ZKVM.Proof.Protocol.Packet
import ZKVM.Proof.Protocol.Rule

/-!
Executable verification and its reduction to a test of a fixed
oracle proof. No honesty of the supplied proof is required.
-/
namespace Uxn.ZK.Proof.Protocol
open RO

structure Transcript where
  commits : List Commit
  packets : List Packet

abbrev Test := Prefix → List Answer → Bool

def checkAll (n : Nat) (cs : List Commit) : List Packet → Read Bool
  | [] => pure true
  | p::ps => do
    let ok ← p.check n cs
    let rest ← checkAll n cs ps
    return ok && rest

def verify (n : Nat) (test : Test) (proof : Transcript) : Read Bool := do
  let ms ← replay n proof.commits
  let ok ← checkAll n proof.commits proof.packets
  return ok && test ms (proof.packets.map Packet.answer)

theorem checkAll_reads (n : Nat) (cs : List Commit) (ps : List Packet) :
    Reads (ps.map (Packet.calls n)).sum (checkAll n cs ps) := by
  induction ps with
  | nil => exact .result true 0
  | cons p ps ih =>
    rw [checkAll,List.map_cons,List.sum_cons]
    exact (p.reads n cs).bind fun _ => ih.bind fun _ => .result _ 0

variable {n : Nat} {cs : List Commit} {ps : List Packet} {a : Oracle}

theorem checkAll_known (ok : (checkAll n cs ps a).1 = true) :
    ∀ p ∈ ps, Packet.Known n cs (checkAll n cs ps a).2.table p := by
  induction ps generalizing a with
  | nil => simp
  | cons p ps ih =>
    let b := p.check n cs a
    change (b.1 && (checkAll n cs ps b.2).1) = true at ok
    obtain ⟨first,rest⟩ := Bool.and_eq_true _ _ |>.mp ok
    intro q mem
    rcases List.mem_cons.mp mem with rfl|tail
    · exact (Packet.known first).extend (((checkAll_reads n cs ps).stable b.2).1)
    · exact ih rest q tail

/-- What the interactive proof must establish on an invalid statement. -/
def Rejects (r : Rule n) (test : Test) :=
  ∀ xs ys, r.safe xs → (∀ a ∈ ys, Answer.Valid xs a) →
    test (xs.map Entry.message) ys = false

/-- The very same verifier, retaining its public transcript for the
statement of an event about the tables used in this run. -/
def report (n : Nat) (test : Test) (proof : Transcript) : Read (Prefix × Bool) := do
  let ms ← replay n proof.commits
  let ok ← checkAll n proof.commits proof.packets
  return (ms,ok && test ms (proof.packets.map Packet.answer))

theorem evidence {test : Test} {proof : Transcript}
    (ok : (report n test proof a).1.2 = true) :
    let g := (report n test proof a).2.table
    let ms := (report n test proof a).1.1
    Logged n g ms ∧ test ms (proof.packets.map Packet.answer) = true ∧
      ((∀ e ∈ view n g ms, Opens n g e) →
        ∀ ans ∈ proof.packets.map Packet.answer, Answer.Valid (view n g ms) ans) := by
  let b := replay n proof.commits a
  let f := checkAll n proof.commits proof.packets b.2
  change (f.1 && test b.1 (proof.packets.map Packet.answer)) = true at ok
  obtain ⟨verified,passed⟩ := Bool.and_eq_true _ _ |>.mp ok
  have ext : Extends b.2 f.2 := ((checkAll_reads n proof.commits proof.packets).stable b.2).1
  refine ⟨(replay_logged _ _ _).extend ext,passed,?_⟩
  intro cells ans mem
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
  exact (checkAll_known verified p hp).valid (replay_commits _ _ _) cells

theorem accepted {test : Test} {proof : Transcript}
    (ok : (verify n test proof a).1 = true) :
    let g := (verify n test proof a).2.table
    ∃ ms, Logged n g ms ∧ ∀ r : Rule n,
      r.safe (view n g ms) → (∀ e ∈ view n g ms, Opens n g e) → ¬ Rejects r test := by
  obtain ⟨log,passed,valid⟩ := evidence (n := n) (a := a) (test := test) (proof := proof) ok
  refine ⟨_,log,?_⟩
  intro r safe cells rejects
  have no := rejects _ _ safe (valid cells)
  rw [view_messages] at no
  exact Bool.false_ne_true (no.symm.trans passed)

end Uxn.ZK.Proof.Protocol

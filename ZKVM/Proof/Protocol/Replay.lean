import ZKVM.Proof.Protocol.Chronology

/-!
The verifier recomputes all challenges, oldest first. The wire
carries only the commitments. The reply bits always come directly
from the shared read-only oracle.
-/
namespace Uxn.ZK.Proof.Protocol
open RO

def request (n : Nat) (c : Commit) (ms : Prefix) :=
  Block.digest (c.width n) (frame n c ms)

def replay (n : Nat) : List Commit → Read Prefix
  | [] => pure []
  | c::cs => do
    let ms ← replay n cs
    return ⟨c,← request n c ms⟩ :: ms

def width (n : Nat) : List Commit → Nat
  | [] => 0
  | c::cs => width n cs + c.width n

theorem request_reads (n : Nat) (c : Commit) (ms : Prefix) :
    Reads (c.width n) (request n c ms) := Block.digest_reads _ _

theorem replay_reads (n : Nat) (cs : List Commit) : Reads (width n cs) (replay n cs) := by
  induction cs with
  | nil => exact .result [] 0
  | cons c cs ih =>
    rw [replay,width]
    exact ih.bind fun ms => (request_reads _ _ _).bind fun _ => .result _ 0

theorem Logged.extend {n : Nat} {ms : Prefix} {a b : Oracle}
    (log : Logged n a.table ms) (ext : Extends a b) : Logged n b.table ms := by
  induction ms with
  | nil => trivial
  | cons m ms ih => exact ⟨log.1.extend ext,ih log.2⟩

theorem replay_cons (n : Nat) (c : Commit) (cs : List Commit) (h : Oracle) :
    replay n (c::cs) h =
      let (ms,b) := replay n cs h
      let (d,g) := request n c ms b
      (⟨c,d⟩ :: ms,g) := rfl

theorem replay_logged (n : Nat) (cs : List Commit) (h : Oracle) :
    Logged n (replay n cs h).2.table (replay n cs h).1 := by
  induction cs with
  | nil => trivial
  | cons c cs ih =>
    rw [replay_cons]
    exact ⟨Block.observed ..,ih.extend
      (((request_reads n c (replay n cs h).1).stable (replay n cs h).2).1)⟩

theorem replay_commits (n : Nat) (cs : List Commit) (h : Oracle) :
    (replay n cs h).1.map Message.commit = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [replay_cons]
    exact congrArg (c :: ·) ih

end Uxn.ZK.Proof.Protocol

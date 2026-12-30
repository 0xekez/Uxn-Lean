import ZKVM.Proof.Protocol.Chronology

/-!
Translate a recorded public transcript into an oracle proof. Each
table is fixed at the cut immediately preceding its own challenge.
An index without a path gets a fixed default. It cannot be queried
successfully with a different value on a good history.
-/
namespace Uxn.ZK.Proof.Protocol
open RO

def table (n : Nat) (t : History) (c : Commit) : Rows :=
  fun i => (Merkle.frozen n t c.root i).getD []

def view (n : Nat) (g : History) : Prefix → List Entry
  | [] => []
  | m::ms =>
    let t := Replies.before (frame n m.commit ms) g
    ⟨m,table n t m.commit⟩ :: view n t ms

def Opens (n : Nat) (g : History) (e : Entry) :=
  ∀ {h id : Nat} {p : Merkle.Path h} {i : Merkle.Index h},
    Merkle.Supported g (3*n) id i p e.message.commit.root → e.rows i = p.data

variable {n Q : Nat} {g t : History} {m : Message} {ms : Prefix}

theorem view_eq (old : t <:+ g) (active : frame n m.commit ms ∈ frames t) :
    view n g (m::ms) = view n t (m::ms) := by
  rw [view,view,before_eq old active]

end Uxn.ZK.Proof.Protocol

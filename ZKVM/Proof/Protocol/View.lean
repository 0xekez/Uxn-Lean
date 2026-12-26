import ZKVM.Proof.Protocol.Chronology

/-!
Translate a recorded public transcript into an oracle proof. Each
table is fixed at the cut immediately preceding its own challenge.
An index without a path gets a fixed default. It cannot be queried
successfully with a different value on a good history.
-/
namespace Uxn.ZK.Proof.Protocol
open RO

abbrev Rows := ∀ {h : Nat}, Merkle.Index h → Bits

structure Entry where
  message : Message
  rows : Rows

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

theorem Logged.view_cons (log : Logged n g (m::ms)) (good : (previous n).Good Q n g)
    (pos : 0 < n) :
    view n g (m::ms) =
      ⟨m,table n (Replies.before (frame n m.commit ms) g) m.commit⟩ :: view n g ms := by
  rw [view]
  cases ms with
  | nil => rfl
  | cons a as =>
    rw [view_eq (first_cut (log.active pos)).past (log.earlier good pos)]

theorem Logged.opens (log : Logged n g ms) (pos : 0 < n)
    (order : (previous n).Good Q n g) (trees : (Merkle.references (root n)).Good Q n g) :
    ∀ e ∈ view n g ms, Opens n g e := by
  induction ms with
  | nil => simp [view]
  | cons m ms ih =>
    rw [log.view_cons order pos]
    intro e mem
    rcases List.mem_cons.mp mem with rfl|rest
    · intro h id p i path
      have name : root n (frame n m.commit ms) = m.commit.root := by rw [root,parse_frame]
      change Merkle.Supported _ _ _ _ _ m.commit.root at path
      rw [← name] at path
      have fixed := path.frozen trees (log.active pos)
      rw [name] at fixed
      exact congrArg (fun v : Option Bits => v.getD []) fixed
    · exact ih log.2 _ rest

end Uxn.ZK.Proof.Protocol

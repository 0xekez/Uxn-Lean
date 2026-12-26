import ZKVM.Proof.Protocol.Verify
import ZKVM.Proof.RO.OpenTree

/-!
Send an oracle table and receive a Fiat–Shamir challenge. Later
tables may depend on any previous responses. The stored trees are
private. Only the chosen paths will be serialized.
-/
namespace Uxn.ZK.Proof.Protocol
open RO

structure Draft where
  height : Nat
  id : Nat
  rows : Merkle.Index height → Bits
  data : Bits
  extra : Nat

structure Layer where
  height : Nat
  id : Nat
  tree : Merkle.Tree height
  data : Bits
  extra : Nat
  reply : Bits

def Layer.commit (l : Layer) : Commit := ⟨l.data,l.tree.root,l.extra⟩

def Layer.message (l : Layer) : Message := ⟨l.commit,l.reply⟩

def Ready (n : Nat) (h : Oracle) (ls : List Layer) :=
  replay n (ls.map Layer.commit) h = (ls.map Layer.message,h) ∧
  ∀ l ∈ ls, Merkle.Replays l.tree (3*n) l.id h

theorem ready_nil (n : Nat) (h : Oracle) : Ready n h [] := ⟨rfl,by simp⟩

variable {n : Nat} {h g : Oracle} {ls : List Layer}

theorem Ready.extend (r : Ready n h ls) (ext : Extends h g) : Ready n g ls := by
  constructor
  · have replayed := ((replay_reads n (ls.map Layer.commit)).stable h).2 g
    rw [r.1] at replayed
    exact replayed ext
  · intro l mem i
    have rerun := ((Merkle.walk_reads (3*n) l.id i (l.tree.path i)).stable h).2 g
    rw [r.2 l mem i] at rerun
    exact rerun ext

def send (n : Nat) (ls : List Layer) (d : Draft) : Read Layer := do
  let t ← Merkle.build (3*n) d.id d.height d.rows
  let reply ← request n ⟨d.data,t.root,d.extra⟩ (ls.map Layer.message)
  return ⟨d.height,d.id,t,d.data,d.extra,reply⟩

theorem send_ready (r : Ready n h ls) (d : Draft) :
    Ready n (send n ls d h).2 ((send n ls d h).1 :: ls) := by
  let t := Merkle.build (3*n) d.id d.height d.rows h
  let c : Commit := ⟨d.data,t.1.root,d.extra⟩
  let a := request n c (ls.map Layer.message) t.2
  have tree : Extends h t.2 := ((Merkle.build_reads (3*n) d.id d.height d.rows).stable h).1
  have reply : Extends t.2 a.2 := ((request_reads n c (ls.map Layer.message)).stable t.2).1
  have prior := r.extend (tree.trans reply)
  constructor
  · change replay n (c::ls.map Layer.commit) a.2 = (⟨c,a.1⟩::ls.map Layer.message,a.2)
    rw [replay_cons,prior.1]
    have same := ((request_reads n c (ls.map Layer.message)).stable t.2).2 a.2 (.refl _)
    change (⟨c,(request n c (ls.map Layer.message) a.2).1⟩ :: ls.map Layer.message,
      (request n c (ls.map Layer.message) a.2).2) = _
    rw [same]
  · intro l mem
    rcases List.mem_cons.mp mem with rfl|old
    · exact Merkle.build_replays (n := 3*n) (id := d.id) (a := h) d.rows reply
    · exact prior.2 l old

theorem send_data (n : Nat) (h : Oracle) (ls : List Layer) (d : Draft) (i : Merkle.Index d.height) :
    ((send n ls d h).1.tree.path i).data = d.rows i :=
  Merkle.build_data (3*n) d.id d.height d.rows h i

end Uxn.ZK.Proof.Protocol

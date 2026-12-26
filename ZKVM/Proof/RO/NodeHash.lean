import ZKVM.Proof.RO.Digest

/-!
Variable-length binary Merkle nodes. The frame has a separate domain
from the public Fiat–Shamir requests. A tree identifier separates
commitments, and explicit tags separate leaves from internal nodes.
-/
namespace Uxn.ZK.Proof.RO.Merkle
open Code (bits)
open private length_delimited from ZKVM.Properties.Encoding

inductive Node where
  | leaf (data : Bits)
  | branch (left right : Bits)

def Node.encode : Node → Bits
  | .leaf data => false :: data
  | .branch left right => true :: (bits left.length ++ left ++ right)

theorem Node.injective {a b : Node} (eq : a.encode = b.encode) : a = b := by
  cases a <;> cases b <;> simp only [Node.encode,List.cons.injEq,List.append_assoc] at eq
  · rw [eq.2]
  · cases eq.1
  · cases eq.1
  · obtain ⟨len,tail⟩ := length_delimited eq.2
    obtain ⟨rfl,rfl⟩ := List.append_inj tail len
    rfl

/-- The empty label is reserved here. Every challenge request has
a nonempty protocol label in this position. -/
private def header : Bits :=
  bits (0,0) ++ compact 0 ++ compact 0 ++ compact 0 ++ bits 0 ++ bits ByteArray.empty

def frame (n id : Nat) (node : Node) := header ++ bits n ++ bits id ++ node.encode

theorem frame_inj {n m id j : Nat} {a b : Node} (same : frame n id a = frame m j b) :
    n = m ∧ id = j ∧ a = b := by
  simp only [frame,List.append_assoc] at same
  obtain ⟨sec,s⟩ := length_delimited (List.append_cancel_left same)
  obtain ⟨tag,s⟩ := length_delimited s
  exact ⟨sec,tag,Node.injective s⟩

def hash (n id : Nat) (node : Node) := Block.digest n (frame n id node)

def Recorded (t : History) (n id : Nat) (node : Node) (d : Bits) :=
  Block.Observed t n (frame n id node) d

theorem recorded (n id : Nat) (node : Node) (h : Oracle) :
    Recorded (hash n id node h).2.table n id node (hash n id node h).1 :=
  Block.observed ..

theorem Recorded.extend {n id : Nat} {node : Node} {d : Bits} {h g : Oracle}
    (a : Recorded h.table n id node d) (ext : Extends h g) : Recorded g.table n id node d :=
  Block.Observed.extend a ext

theorem Recorded.unique {t : History} {n id : Nat} {a b : Node} {d : Bits}
    (ha : Recorded t n id a d) (hb : Recorded t n id b d) (clean : ¬ Block.Collision n t) :
    a = b := (frame_inj (Block.Observed.unique ha hb clean)).2.2

end Uxn.ZK.Proof.RO.Merkle

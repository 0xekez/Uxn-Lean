import ZKVM.Proof.RO.Guard

/-!
The Fiat–Shamir request contains the whole public transcript. Each
round contributes its message, Merkle root and previous reply. Only
the new fields get length tags. The old transcript is an unchanged
suffix, so framing does not double its size at every round.
-/
namespace Uxn.ZK.Proof.Protocol
open Code (bits)
open RO
open private length_delimited from ZKVM.Properties.Encoding

structure Commit where
  data : Bits
  root : Bits
  extra : Nat
  deriving Inhabited

def Commit.width (c : Commit) (n : Nat) := n + (2*n + c.extra)

theorem Commit.wide (c : Commit) (n : Nat) : 3*n ≤ c.width n := by unfold width; omega

structure Message where
  commit : Commit
  reply : Bits

abbrev Prefix := List Message

def sized (s : Bits) := bits s.length ++ s

private theorem sized_inj {s t a b : Bits} (eq : sized s ++ a = sized t ++ b) :
    s = t ∧ a = b := by
  simp only [sized,List.append_assoc] at eq
  obtain ⟨len,rest⟩ := length_delimited eq
  exact List.append_inj rest len

def Commit.encode (c : Commit) := bits c.extra ++ sized c.data ++ sized c.root

private theorem unpack {x y : Commit} {a b : Bits}
    (eq : x.encode ++ a = y.encode ++ b) : x = y ∧ a = b := by
  simp only [Commit.encode,List.append_assoc] at eq
  obtain ⟨extra,e⟩ := length_delimited eq
  obtain ⟨data,e⟩ := sized_inj e
  obtain ⟨root,rfl⟩ := sized_inj e
  cases x; cases y
  simp_all

def history : Prefix → Bits
  | [] => [false]
  | m::ms => true :: (sized m.reply ++ m.commit.encode ++ history ms)

def frame (n : Nat) (c : Commit) (ms : Prefix) :=
  true :: (bits n ++ c.encode ++ history ms)

theorem separated (n : Nat) (c : Commit) (ms : Prefix) (l id : Nat) (node : Merkle.Node) :
    frame n c ms ≠ Merkle.frame l id node := fun h => Bool.false_ne_true (List.cons.inj h).1.symm

theorem history_injective : Function.Injective history := by
  intro xs ys eq
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [history]
  | cons x xs ih =>
    cases ys with
    | nil => simp [history] at eq
    | cons y ys =>
      rw [history,history,List.cons.injEq,List.append_assoc,List.append_assoc] at eq
      obtain ⟨reply,e⟩ := sized_inj eq.2
      obtain ⟨commit,rest⟩ := unpack e
      obtain rfl := ih rest
      cases x; cases y
      simp_all

theorem frame_injective {n k : Nat} {c d : Commit} {xs ys : Prefix}
    (same : frame n c xs = frame k d ys) : n = k ∧ c = d ∧ xs = ys := by
  simp only [frame,List.cons.injEq,List.append_assoc] at same
  obtain ⟨sec,e⟩ := length_delimited same.2
  obtain ⟨commit,rest⟩ := unpack e
  exact ⟨sec,commit,history_injective rest⟩

/-- Proof-side inverse. Malformed keys may be charged just like real ones. -/
noncomputable def parse (n : Nat) : Bits → Commit × Prefix :=
  Function.invFun fun p => frame n p.1 p.2

theorem parse_frame (n : Nat) (c : Commit) (ms : Prefix) :
    parse n (frame n c ms) = (c,ms) := by
  have inj : Function.Injective fun p : Commit × Prefix => frame n p.1 p.2 :=
    fun _ _ h => Prod.ext (frame_injective h).2.1 (frame_injective h).2.2
  exact Function.leftInverse_invFun inj (c,ms)

end Uxn.ZK.Proof.Protocol

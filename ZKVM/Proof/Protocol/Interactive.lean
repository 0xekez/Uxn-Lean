import ZKVM.Proof.RO.Index
import ZKVM.ZK

/-!
The public messages and the logical rows fixed before each reply.
The algebraic rule and local tests can be used with different mechanisms
for producing challenges and authenticating the queried cells.
-/
namespace Uxn.ZK.Proof.Protocol
open RO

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

abbrev Rows := ∀ {h : Nat}, Merkle.Index h → Bits

structure Entry where
  message : Message
  rows : Rows

structure Rule (n : Nat) where
  safe : List Entry → Prop
  init : safe []
  step : ∀ (xs : List Entry) (c : Commit) (rows : Rows),
    ∃ bad : List Bits, bad.length ≤ 2^(2*n+c.extra) ∧
      ∀ d : Bits, d.length = c.width n → safe xs → d ∉ bad →
        safe (⟨⟨c,d⟩,rows⟩ :: xs)

structure Query where
  position : Nat
  height : Nat
  tree : Nat
  index : Merkle.Index height

structure Answer extends Query where
  data : Bits

def Answer.Valid (xs : List Entry) (a : Answer) :=
  ∃ e, xs[a.position]? = some e ∧ e.rows a.index = a.data

abbrev Test := Prefix → List Answer → Bool

/-- What the interactive proof must establish on an invalid statement. -/
def Rejects {n : Nat} (r : Rule n) (test : Test) :=
  ∀ xs ys, r.safe xs → (∀ a ∈ ys, Answer.Valid xs a) →
    test (xs.map Entry.message) ys = false

abbrev Tests := Nat → PublicInput → PublicOutput → Test

def Interactive (tests : Tests) (n : Nat) :=
  ∃ r : Rule n, ∀ x y, (¬ ∃ w, Executes x w y) → Rejects r (tests n x y)

end Uxn.ZK.Proof.Protocol

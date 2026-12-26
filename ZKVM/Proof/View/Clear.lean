import ZKVM.Proof.View.Reveal

/-!
The two birthday bounds needed by the simulation. A chooser key
may predict a salt, a child or the first root, even if that key
is malformed. The predicates concern only the actual chooser
history and the finite blocks used for the top tree.
-/
namespace Uxn.ZK.Proof.View
open RO Merkle

def Clear {I : Type} (x : I → Bits) (denied : List Bits) :=
  Function.Injective x ∧ ∀ i, x i ∉ denied

def leftChild (s : Bits) :=
  match Node.read s with
  | .leaf _ => []
  | .branch l _ => l

noncomputable def guesses (n : Nat) (t : History) :=
  (frames t).map leftChild ++ (frames t).map (Protocol.root n)

def endings (n : Nat) (t : History) := (frames t).map (suffix (3*n))

theorem guesses_length (n : Nat) (t : History) : (guesses n t).length = 2*t.length := by
  simp [guesses,frames,two_mul]

theorem endings_length (n : Nat) (t : History) : (endings n t).length = t.length := by
  simp [endings,frames]

end Uxn.ZK.Proof.View

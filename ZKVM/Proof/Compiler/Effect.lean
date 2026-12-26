import ZKVM.Proof.Compiler.Compose

/-!
Basic edges. Read-only queries only ask for unprogrammed bits. The
simulator also has the operation that supplies a bit on a miss.
-/
namespace Uxn.ZK.Proof.Compiler
open Cost

def advance (n : Nat) (r : Coins) : Coins := fun i => r (n+i)

@[simp] theorem advance_zero (r : Coins) : advance 0 r = r := by
  funext i
  simp [advance]

theorem advance_add (n m : Nat) (r : Coins) :
    advance (n+m) r = advance m (advance n r) := by
  funext i
  simp [advance,Nat.add_assoc]

theorem advance_one (r : Coins) : advance 1 r = r ∘ Nat.succ := by
  funext i
  simp [advance,Nat.add_comm]

namespace Block
variable {A : Type} (mode : Access) (s : Store) (r : Coins) (g : Oracle)

def edge (f : Heads → Bool → Action A) : Block A where
  State := Unit
  finite := inferInstance
  entry := ()
  step _ t b := (f t b).map Sum.inr

def move (f : Heads → Bool → A × Edits) : Block A :=
  edge fun t b => .move (f t b).1 (f t b).2

theorem moved (f : Heads → Bool → A × Edits) :
    (move f).Runs mode ⟨s,r,g⟩ 1 (f s.tops (r 0)).1
      ⟨s.change (f s.tops (r 0)).2,advance 1 r,g⟩ := by
  rw [advance_one]
  exact .next rfl .done

def ask (p : Option Bool := none) : Block Bool :=
  edge fun _ _ => .query id p

theorem asked {p : Option Bool} (ok : mode = .simulation ∨ p = none) :
    let reply := g.answer s.key p
    (ask p).Runs mode ⟨s,r,g⟩ 1 reply.1 ⟨{s with key := []},advance 1 r,reply.2⟩ := by
  have allowed : ¬ (mode = .readOnly ∧ p.isSome) := by
    rcases ok with rfl | rfl <;> simp
  rw [advance_one]
  exact .next (by simp only [ask,edge,Action.map,Action.advance,if_neg allowed]; rfl) .done

def coin : Block Bool := move fun _ b => (b,fun _ => .keep)

theorem toss :
    coin.Runs mode ⟨s,r,g⟩ 1 (r 0) ⟨s,advance 1 r,g⟩ :=
  moved mode s r g (fun _ b => (b,fun _ => .keep))

end Block
end Uxn.ZK.Proof.Compiler

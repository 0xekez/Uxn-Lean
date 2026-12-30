import ZKVM.Proof.History
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Fintype.EquivFin

/-!
Finite control with exit ports. Each edge consumes exactly one
machine tick, including a query that hits a previous oracle entry.
Exit ports can be wired directly to another finite control graph.
-/
namespace Uxn.ZK.Proof.Compiler
open Uxn.ZK.Proof.Cost

abbrev Heads := Cost.Stack → Option Bool
abbrev Edits := Cost.Stack → Edit

structure Store where
  io : Bits
  key : Bits
  work : Bits

namespace Store

def read (s : Store) : Cost.Stack → Bits
  | .io => s.io
  | .key => s.key
  | .work => s.work

def tops (s : Store) : Heads := fun i => (s.read i).head?

def change (s : Store) (e : Edits) : Store :=
  ⟨edit (e .io) s.io,edit (e .key) s.key,edit (e .work) s.work⟩

theorem changed (s : Store) (e : Edits) :
    (s.change e).read = fun i => edit (e i) (s.read i) := by
  funext i
  cases i <;> rfl

end Store

structure Config where
  store : Store
  tape : Coins
  oracle : Oracle

inductive Action (Q : Type)
  | move (next : Q) (change : Edits)
  | query (next : Bool → Q) (program : Option Bool)

namespace Action
variable {Q R : Type}

def map (f : Q → R) : Action Q → Action R
  | .move q e => .move (f q) e
  | .query k p => .query (f ∘ k) p

def advance (mode : Access) (c : Config) : Action Q → Option (Q × Config)
  | .move q e => some (q,⟨c.store.change e,c.tape ∘ Nat.succ,c.oracle⟩)
  | .query k p =>
    if mode = .readOnly ∧ p.isSome then none
    else
      let z := c.oracle.answer c.store.key p
      some (k z.1,⟨{c.store with key := []},c.tape ∘ Nat.succ,z.2⟩)

theorem mapped (f : Q → R) (mode : Access) (c : Config) (a : Action Q) :
    (a.map f).advance mode c = (a.advance mode c).map (Prod.map f id) := by
  cases a with
  | move => rfl
  | query =>
    simp only [map,advance]
    split <;> rfl

end Action

structure Block (A : Type) where
  State : Type
  finite : Finite State
  entry : State
  step : State → Heads → Bool → Action (State ⊕ A)

attribute [instance] Block.finite

namespace Block
variable {A B : Type}

inductive Walk (p : Block A) (mode : Access) :
    p.State ⊕ A → Config → Nat → p.State ⊕ A → Config → Prop
  | done : Walk p mode q c 0 q c
  | next {q : p.State} {c : Config}
      (step : (p.step q c.store.tops (c.tape 0)).advance mode c = some (u,d))
      (tail : Walk p mode u d n v z) :
      Walk p mode (.inl q) c (n+1) v z

def Runs (p : Block A) (mode : Access) (c : Config) (t : Nat) (a : A) (d : Config) :=
  p.Walk mode (.inl p.entry) c t (.inr a) d

variable {p : Block A} {q : Block B} {mode : Access} {c d e : Config} {n m : Nat}
    {i j k : p.State ⊕ A}

theorem Walk.append (x : p.Walk mode i c n j d) (y : p.Walk mode j d m k e) :
    p.Walk mode i c (n+m) k e := by
  induction x with
  | done => simpa using y
  | next step _ ih => rw [Nat.succ_add]; exact .next step (ih y)

theorem Walk.map (f : p.State → q.State) (g : p.State ⊕ A → q.State ⊕ B)
    (start : ∀ s, g (.inl s) = .inl (f s))
    (link : ∀ s tops b, q.step (f s) tops b = (p.step s tops b).map g)
    (x : p.Walk mode i c n j d) : q.Walk mode (g i) c n (g j) d := by
  induction x with
  | done => exact .done
  | next step _ ih =>
    rw [start]
    exact .next (by rw [link,Action.mapped,step]; rfl) ih

end Block
end Uxn.ZK.Proof.Compiler

import ZKVM.Proof.History

/-! The clients only see reply bits. A program request is legal only
inside the simulator. Its effect on an old key is observable by a later
read. The hidden state and the accounting of consumed coins are private. -/
namespace Uxn.ZK.Proof.Oracles

structure Service where
  State : Type
  start : Coins → State
  answer : Bits → Option Bool → State → Bool × State

abbrev reference : Service where
  State := Oracle
  start r := { tape := r }
  answer k p g := g.answer k p

inductive Tree (α : Type)
  | done (value : α)
  | ask (key : Bits) (program : Option Bool) (next : Bool → Tree α)

namespace Tree
variable {α β : Type}

def run (o : Service) : Tree α → o.State → α × o.State
  | .done x, s => (x,s)
  | .ask k p next, s =>
    let z := o.answer k p s
    run o (next z.1) z.2

def eval (o : Service) (t : Tree α) (r : Coins) : α :=
  (run o t (o.start r)).1

inductive ReadOnly : Tree α → Prop
  | done (x : α) : ReadOnly (.done x)
  | ask (k : Bits) {next : Bool → Tree α} (more : ∀ b, ReadOnly (next b)) :
      ReadOnly (.ask k none next)

def bind (t : Tree α) (f : α → Tree β) : Tree β :=
  match t with
  | .done a => f a
  | .ask k p next => .ask k p fun b => (next b).bind f

theorem run_bind (o : Service) (t : Tree α) (f : α → Tree β) (s : o.State) :
    run o (bind t f) s = run o (f (run o t s).1) (run o t s).2 := by
  induction t generalizing s with
  | done => rfl
  | ask k p next ih => simp only [bind,run,ih]

theorem ReadOnly.bind {t : Tree α} (h : ReadOnly t) {f : α → Tree β}
    (ok : ∀ a, ReadOnly (f a)) : ReadOnly (t.bind f) := by
  induction h with
  | done a => exact ok a
  | ask k _ ih => exact .ask k ih

end Tree

/-- Pointwise support of read-only observations, even on exceptional
initial states. There is no probability condition here. -/
def Supported (o : Service) : Prop :=
  ∀ (t : Tree Bool), t.ReadOnly → ∀ s : o.State, ∃ g : Oracle,
    (t.run o s).1 = (t.run reference g).1

/-- Matching finite experiments once the oracle portion of the
zero-padded tape is long enough. The cut-off may depend on the tree. -/
def Exact (o : Service) : Prop :=
  ∀ t : Tree Bool, ∃ m₀, ∀ m ≥ m₀,
    Game.wins m (t.eval o) = Game.wins m (t.eval reference)

end Uxn.ZK.Proof.Oracles

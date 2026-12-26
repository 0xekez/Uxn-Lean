import ZKVM.Proof.Universal.Engine
import ZKVM.Proof.Universal.Architecture

/-! A circuit compiler supplies the application relation, the honest
assignment and the first-round binding proof. The STARK discharges the
remaining algebra, exact receipt bound and statement binding uniformly
even for adaptively selected public inputs. -/
namespace Uxn.ZK.Proof.Universal
open Protocol

structure Instance (n : Nat) where
  capacity : Nat
  height : Nat
  base : Nat
  aux : Nat
  slots : Nat
  circuit : Circuit n capacity height base aux slots

abbrev Instance.Witness {n : Nat} (i : Instance n) :=
  Circuit.Witness i.capacity i.height i.base i.aux

variable {W : Type} {front : Front W}

structure Family (front : Front W) where
  task : (n : Nat) → PublicInput → PublicOutput → Instance n
  assignment : ∀ n x y, W → (task n x y).Witness
  realize : ∀ n x y t, front.valid x y t →
    (task n x y).circuit.Honest (assignment n x y t)
  bound : ∀ n x y, (task n x y).circuit.Binding (∃ t, front.valid x y t)
  capacity : Size.Poly (fun n x y => (task n x y).capacity)
  height : Size.Poly (fun n x y => (task n x y).height)
  cols : Size.Poly (fun n x y => (task n x y).base + (task n x y).aux)
  slots : Size.Poly (fun n x y => (task n x y).slots)

abbrev Simulation := Nat → PublicInput → PublicOutput → Coins → RO.Read (Option Bits)

namespace Family
variable (f : Family front) (sim : Simulation)

def argument : Argument W where
  send n x y t coins :=
    let i := f.task n x y
    Engine.prove i.circuit (statement (x,y)) (f.assignment n x y t)
      (Circuit.random n i.capacity i.height i.base i.aux i.slots coins)
  tests n x y := (f.task n x y).circuit.check (statement (x,y))
  simulate := sim
  limit n x y := (f.task n x y).circuit.cap

theorem succinct : Size.Poly (f.argument sim).limit :=
  Fri.Budget.succinct f.capacity f.height
    (f.cols.mono fun _ _ _ => Nat.le_add_right ..)
    (f.cols.mono fun _ _ _ => Nat.le_add_left ..) f.slots

def select (n : Nat) (a : Claim) :=
  let v := (f.task n a.1 a.2).circuit
  v.plan.rule (v.prior (f.bound n a.1 a.2))

noncomputable def choose (n : Nat) (c : Commit) (_ : Rows) : Rule n := by
  classical
  exact if h : ∃ a, statement a = c.data then f.select n h.choose else .trivialRule n

theorem sound (n : Nat) (x : PublicInput) (y : PublicOutput)
    (no : ¬ ∃ t, front.valid x y t) :
    Rejects (Rule.dispatch (f.choose n)) ((f.argument sim).tests n x y) := by
  intro xs as safe valid
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨⟨e,found,tag⟩,passed⟩ := pinned_iff.mp yes
  have prior := safe e found
  have eq : f.choose n e.message.commit e.rows = f.select n (x,y) := by
    have pre : ∃ a, statement a = e.message.commit.data := ⟨_,tag.symm⟩
    rw [choose,dif_pos pre]
    exact congrArg _ (statement_injective (pre.choose_spec.trans tag))
  rw [eq] at prior
  exact no ((f.task n x y).circuit.sound (f.bound n x y) prior valid passed)

theorem algebra : Algebra front (f.argument sim) where
  honest n x y t coins g ok := by
    let i := f.task n x y
    let r := Circuit.random n i.capacity i.height i.base i.aux i.slots coins
    let tag := statement (x,y)
    simp only [argument,Engine.prove_eq]
    have accepted := Circuit.complete (f.realize n x y t ok) tag r g
    exact ⟨congrArg Prod.fst accepted,
      Circuit.bounded i.circuit tag _ r g (Circuit.salt_size coins)⟩
  extract n _ := ⟨Rule.dispatch (f.choose n),f.sound sim n⟩

end Family
end Uxn.ZK.Proof.Universal

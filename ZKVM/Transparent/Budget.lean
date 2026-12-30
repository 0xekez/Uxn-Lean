import ZKVM.Transparent.Experiment

/-! Bounded trees, allowing the simulator to program a fresh bit.
A new key uses one bit of the lazy oracle tape even on a programming
instruction. The two branches may then be identical. -/
namespace Uxn.ZK.Transparent
open Proof.Oracles
open Proof.Uniform
open Proof.RO (History Reads)
open Code (bits)

variable {α β : Type} {n q u k e : Nat}

inductive Calls : Nat → Client α → Prop
  | done (a : α) (q : Nat) : Calls q (.done a)
  | ask {q : Nat} (key : Bits) (p : Option Bool) {f : Bool → Client α}
      (more : ∀ b, Calls q (f b)) : Calls (q+1) (.ask key p f)

namespace Calls

theorem weaken {t : Client α} (h : Calls q t) (le : q ≤ k) : Calls k t := by
  induction h generalizing k with
  | done => exact .done ..
  | ask key p _ ih =>
    cases k with
    | zero => omega
    | succ => exact .ask key p fun b => ih b (by omega)

theorem bind {t : Client α} {f : α → Client β} (h : Calls q t) (more : ∀ a, Calls k (f a)) :
    Calls (q+k) (t.bind f) := by
  induction h with
  | done a q => exact (more a).weaken (Nat.le_add_left ..)
  | ask key p _ ih =>
    rw [Nat.succ_add,Tree.bind]
    exact .ask key p ih

theorem map {t : Client α} (h : Calls q t) (f : α → β) :
    Calls q (t.bind fun a => .done (f a)) :=
  h.bind (k := 0) fun _ => .done ..

theorem steps (M : Proof.Cost.Machine) (mode : Proof.Cost.Access) (q : Nat)
    (j : Fin M.states) (s : Proof.Cost.Stack → Bits) (r : Coins) :
    Calls q (Proof.Oracles.steps M mode q j s r) := by
  induction q generalizing j s r with
  | zero => exact .done ..
  | succ q ih =>
    rw [Proof.Oracles.steps]
    cases M.step j (fun i => (s i).head?) (r 0) with
    | halt => exact .done ..
    | move => exact (ih ..).weaken (Nat.le_succ _)
    | query =>
      dsimp only
      split
      · exact .done ..
      · exact .ask _ _ (fun _ => ih ..)

theorem reads {t : Client α} (h : Calls q t) (ro : t.ReadOnly) :
    Reads q (t.run reference) := by
  induction h with
  | done => exact .result ..
  | ask key p _ ih =>
    cases ro with
    | ask _ more =>
      exact .query (next := fun _ => _) key (fun b => ih b (more b))

/-- Deferred decisions for a programmable prefix of either game. -/
theorem choose {t : Client α} (h : Calls q t) (a b : α → Proof.Oracle → Nat)
    (s : History) (room : q+k ≤ u)
    (after : ∀ z (s' : History), s'.length ≤ s.length+q →
      ∀ v, k ≤ v → Distance n e v s' (a z) (b z)) :
    Distance n e u s (Proof.Uniform.play (t.run reference) a)
      (Proof.Uniform.play (t.run reference) b) := by
  induction h generalizing u s with
  | done x => exact after x s (Nat.le_add_right ..) u (by omega)
  | @ask q key p f more ih =>
    cases hit : s.lookup key with
    | some z =>
      specialize ih z s (u := u) (by omega)
        (fun x s' le => after x s' (by omega))
      simpa only [Distance,Proof.Uniform.play,Tree.run,reference,Proof.Oracle.answer,hit] using ih
    | none =>
      cases u with
      | zero => omega
      | succ u =>
        have go (z : Bool) := ih (p.getD z) ((key,p.getD z)::s) (u := u) (by omega)
          (fun x s' le => after x s' (by simp only [List.length_cons] at le; omega))
        have add := Gap.add (go false) (go true)
        rw [Distance,tally_next,tally_next,Nat.pow_succ,Nat.mul_two,Nat.add_mul]
        simpa only [Distance,Proof.Uniform.play,Tree.run,reference,Proof.Oracle.answer,hit,Function.comp_def,cons] using add

end Calls

theorem steps_coins (M : Proof.Cost.Machine) (mode : Proof.Cost.Access) (q : Nat)
    (j : Fin M.states) (s : Proof.Cost.Stack → Bits) {r p : Coins}
    (eq : ∀ i < q, r i = p i) :
    steps M mode q j s r = steps M mode q j s p := by
  induction q generalizing j s r p with
  | zero => rfl
  | succ q ih =>
    have tail : ∀ i < q, (r ∘ Nat.succ) i = (p ∘ Nat.succ) i :=
      fun i h => eq _ (Nat.succ_lt_succ h)
    rw [steps,steps,eq 0 (Nat.zero_lt_succ _)]
    cases M.step j (fun i => (s i).head?) (p 0) with
    | halt => rfl
    | move => exact ih _ _ tail
    | query =>
      dsimp only
      split
      · rfl
      · exact congrArg (Tree.ask _ _) (funext fun _ => ih _ _ tail)

end Uxn.ZK.Transparent

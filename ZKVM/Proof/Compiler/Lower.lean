import ZKVM.Proof.Compiler.Compose

/-!
Number the finite control states and connect every exit to halt.
The cost of a terminating block is its edge count plus one tick.
-/
namespace Uxn.ZK.Proof.Compiler
open Uxn.ZK.Proof.Cost

def initial (input : Bits) (r : Coins) (g : Oracle) : Config :=
  ⟨⟨input,[],[]⟩,r,g⟩

namespace Block
variable (p : Block Unit) {m : Nat} (e : p.State ⊕ Unit ≃ Fin m)

private abbrev lower : Machine where
  states := m
  start := e (.inl p.entry)
  step q tops b :=
    match e.symm q with
    | .inr _ => .halt
    | .inl i =>
      match p.step i tops b with
      | .move j a => .move (e j) a
      | .query k prog => .query (e ∘ k) prog

private theorem trace {mode : Access} {c d : Config} {n : Nat} {i j : p.State ⊕ Unit}
    (w : p.Walk mode i c n j d) (t : Nat) :
    (p.lower e).run mode (n+t) (e i) c.store.read c.tape c.oracle =
      (p.lower e).run mode t (e j) d.store.read d.tape d.oracle := by
  induction w with
  | done => rw [Nat.zero_add]
  | @next u v n _ _ q c step _ ih =>
    rw [Nat.add_right_comm n 1 t,Nat.add_one,Machine.run.eq_2]
    rw [show (fun i => (c.store.read i).head?) = c.store.tops from rfl]
    cases a : p.step q c.store.tops (c.tape 0) with
    | move j ed =>
      rw [a,Action.advance] at step
      cases step
      simpa only [lower,Equiv.symm_apply_apply,a,Store.changed] using ih
    | query k prog =>
      rw [a,Action.advance] at step
      by_cases denied : mode = .readOnly ∧ prog.isSome
      · rw [if_pos denied] at step
        contradiction
      rw [if_neg denied] at step
      cases step
      simp only [Equiv.symm_apply_apply,a,if_neg denied,Function.comp_apply]
      refine Eq.trans ?_ ih
      congr 1
      funext i
      cases i <;> rfl

def Implements (M : Machine) : Prop :=
  ∀ {mode input r g n d}, p.Runs mode (initial input r g) n () d →
    ∀ t, n < t → M.eval mode t input r g = (some d.store.io,d.oracle)

private theorem correct : p.Implements (p.lower e) := by
  intro mode input r g n d run t lt
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt lt)
  rw [Nat.succ_add,← Nat.add_succ]
  unfold Machine.eval
  refine Eq.trans ?_ ((trace p e run (a+1)).trans ?_)
  · congr 1
    funext i
    cases i <;> rfl
  · rw [Nat.add_one,Machine.run.eq_2]
    simp only [Equiv.symm_apply_apply]
    rfl

noncomputable def compile : Machine :=
  p.lower (Classical.choice (Finite.exists_equiv_fin (p.State ⊕ Unit)).choose_spec)

theorem compiled : p.Implements p.compile := correct p _

end Block
end Uxn.ZK.Proof.Compiler

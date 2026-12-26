import ZKVM.Proof.View.Build

/-!
Couple two oracle states that differ only on a set of leaf frames
in the first commitment. All subsequent prover queries use other
frames. There is no restriction on the chooser's original table.
-/
namespace Uxn.ZK.Proof.View
open RO

structure Agree (P : Bits → Prop) (g h : Oracle) : Prop where
  tape : g.tape = h.tape
  table : ∀ k, ¬ P (frameOf k) → g.table.lookup k = h.table.lookup k

variable {P : Bits → Prop} {g h : Oracle} {top : Nat}

theorem run_bind {α β : Type} (u : Read α) (v : α → Read β) (a : Oracle) :
    (u >>= v) a = v (u a).1 (u a).2 := rfl

namespace Agree

theorem bit (a : Agree P g h) (k : Bits) (out : ¬ P (frameOf k)) :
    (RO.bit k g).1 = (RO.bit k h).1 ∧ Agree P (RO.bit k g).2 (RO.bit k h).2 := by
  simp only [RO.bit,Oracle.answer,a.table k out,a.tape]
  cases h.table.lookup k with
  | some => exact ⟨rfl,a⟩
  | none =>
    refine ⟨rfl,rfl,?_⟩
    intro x hx
    simp only [List.lookup,a.table x hx]

theorem ask (a : Agree P g h) (ks : List Bits) (out : ∀ k ∈ ks, ¬ P (frameOf k)) :
    (Batch.ask ks g).1 = (Batch.ask ks h).1 ∧ Agree P (Batch.ask ks g).2 (Batch.ask ks h).2 := by
  induction ks generalizing g h with
  | nil => exact ⟨rfl,a⟩
  | cons k ks ih =>
    obtain ⟨head,next⟩ := a.bit k (out _ (.head _))
    obtain ⟨tail,agree⟩ := ih next fun x mem => out x (.tail _ mem)
    rw [Batch.ask]
    simp only [bind,StateT.bind,pure,StateT.pure]
    exact ⟨congrArg₂ List.cons head tail,agree⟩

theorem digest (a : Agree P g h) (n : Nat) (s : Bits) (out : ¬ P s) :
    (Block.digest n s g).1 = (Block.digest n s h).1 ∧
      Agree P (Block.digest n s g).2 (Block.digest n s h).2 := by
  apply a.ask
  intro k mem
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  rwa [frameOf_key]

end Agree

end Uxn.ZK.Proof.View

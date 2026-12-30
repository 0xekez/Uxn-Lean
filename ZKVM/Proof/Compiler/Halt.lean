import ZKVM.Proof.History

/-!
A halted computation is independent of the remaining fuel. In
particular a verifier that finishes with a rejection cannot have
accepted at any earlier time.
-/
namespace Uxn.ZK.Proof.Compiler
open Uxn.ZK.Proof.Cost

theorem halted {p : Machine} {mode : Access} {i : Fin p.states}
    {s : Cost.Stack → Bits} {r : Coins} {g h : Oracle} {y : Bits} {k t : Nat}
    (out : p.run mode k i s r g = (some y,h)) (le : k ≤ t) :
    p.run mode t i s r g = (some y,h) := by
  induction k generalizing i s r g t with
  | zero => rw [Machine.run] at out; cases out
  | succ k ih =>
    cases t with
    | zero => omega
    | succ t =>
      rw [Machine.run] at out ⊢
      cases step : p.step i (fun j => (s j).head?) (r 0) with
      | halt => rwa [step] at out
      | move q a =>
        rw [step] at out
        exact ih out (Nat.le_of_succ_le_succ le)
      | query f program =>
        rw [step] at out
        simp only at out ⊢
        split at out
        · cases out
        · next allowed =>
          rw [if_neg allowed]
          exact ih out (Nat.le_of_succ_le_succ le)

theorem unique {p : Machine} {mode : Access} {input x y : Bits} {r : Coins}
    {g h j : Oracle} {k t : Nat}
    (a : p.eval mode k input r g = (some x,h)) (b : p.eval mode t input r g = (some y,j)) :
    (some x,h) = (some y,j) :=
  (halted a (Nat.le_max_left k t)).symm.trans (halted b (Nat.le_max_right k t))

end Uxn.ZK.Proof.Compiler

import ZKVM.Proof.RO.Coins

/-!
Bound the number of calls to the bit oracle along every branch.
There is no requirement that a query be new, or that the program
read a whole reply at once. This counts calls, not machine steps.
-/
namespace Uxn.ZK.Proof.RO
open Uxn.ZK.Proof.Cost

inductive Reads : Nat → Read α → Prop
  | result (a : α) (n : Nat) : Reads n (pure a)
  | query {n : Nat} (k : Bits) {next : Bool → Read α} (more : ∀ b, Reads n (next b)) :
      Reads (n+1) (bit k >>= next)

namespace Reads
variable {m n : Nat} {f : Read α}

theorem stable (path : Reads n f) : Stable f := by
  induction path with
  | result => exact Stable.pure _
  | query k _ ih => exact (bit_stable k).bind ih

theorem weaken (r : Reads m f) (le : m ≤ n) : Reads n f := by
  induction r generalizing n with
  | result => exact result ..
  | query k _ ih =>
    cases n with
    | zero => omega
    | succ n => exact query k fun b => ih b (by omega)

theorem bind {g : α → Read β} (r : Reads m f) (s : ∀ x, Reads n (g x)) :
    Reads (m+n) (f >>= g) := by
  induction r with
  | result a t => exact (s a).weaken (Nat.le_add_left n t)
  | query k next ih =>
    rw [bind_assoc,Nat.succ_add]
    exact query k ih

theorem single (k : Bits) : Reads 1 (bit k) := by
  rw [← bind_pure (bit k)]
  exact query k (fun b => result b 0)

theorem machine (a : Machine) (t : Nat) (q : Fin a.states) (s : Cost.Stack → Bits)
    (coins : Coins) : Reads t (a.run .readOnly t q s coins) := by
  induction t generalizing q s coins with
  | zero => exact result none 0
  | succ t ih =>
    simp only [Machine.run]
    cases a.step q (fun i => (s i).head?) (coins 0) with
    | halt => exact result _ _
    | move next change =>
      exact (ih next (fun i => edit (change i) (s i)) (coins ∘ Nat.succ)).weaken (by omega)
    | query next p =>
      cases p with
      | some => exact result none _
      | none =>
        exact query (next := fun b => a.run .readOnly t (next b)
          (fun | .key => [] | i => s i) (coins ∘ Nat.succ)) (s .key) fun _ => ih _ _ _

theorem ppt (a : Cost.PPT) (input : Bits) (coins : Coins) :
    Reads ((input.length+2)^a.degree) (a.eval .readOnly input coins) :=
  machine a.machine _ _ _ _

end Reads
end Uxn.ZK.Proof.RO

import ZKVM.Proof.Oracles.Machines

/-! A client with a fixed clock generates only a bounded family of
experiments as its private tape varies. We use this through a uniform
bound for any natural-valued observation, including a tape cut-off. -/
namespace Uxn.ZK.Proof.Oracles
open Uxn.ZK.Proof.Cost

def Limited {ι α : Type} (f : ι → α) : Prop :=
  ∀ w : α → Nat, ∃ b, ∀ i, w (f i) ≤ b

namespace Limited
variable {ι α β γ : Type}

theorem bound {f : ι → α} (h : Limited f) (w : α → Nat) :
    ∃ b, ∀ i, w (f i) ≤ b := h w

theorem const (x : α) : Limited (fun _ : ι => x) :=
  fun w => ⟨w x,fun _ => Nat.le_refl _⟩

theorem map {f : ι → α} (h : Limited f) (g : α → β) : Limited (fun i => g (f i)) :=
  fun w => h (fun a => w (g a))

/-- Choose a bound for each fixed argument, then bound those bounds
over the arguments that actually occur. No independence is required. -/
theorem diagonal {f : ι → α} {g : ι → α → β}
    (h : Limited f) (k : ∀ a, Limited (fun i => g i a)) :
    Limited (fun i => g i (f i)) := by
  intro w
  obtain ⟨b,hb⟩ := h (fun a => Classical.choose (k a w))
  exact ⟨b,fun i => Nat.le_trans (Classical.choose_spec (k (f i) w) i) (hb i)⟩

theorem combine {f : ι → α} {g : ι → β} (h : Limited f) (k : Limited g) (u : α → β → γ) :
    Limited (fun i => u (f i) (g i)) :=
  h.diagonal (g := fun i a => u a (g i)) (fun a => k.map (u a))

private theorem pair (f : ι → Bool → α) (h : ∀ b, Limited (fun i => f i b)) : Limited f := by
  let both (l r : α) (b : Bool) := if b then r else l
  have eq : (fun i => both (f i false) (f i true)) = f := by
    funext i b
    cases b <;> rfl
  rw [← eq]
  exact (h false).combine (h true) both

theorem bind {t : ι → Tree α} {f : ι → α → Tree β}
    (h : Limited t) (k : ∀ a, Limited (fun i => f i a)) :
    Limited (fun i => (t i).bind (f i)) := by
  refine h.diagonal (g := fun i a => a.bind (f i)) ?_
  intro a
  induction a with
  | done a => exact k a
  | ask key p next ih =>
    exact (pair (fun i b => (next b).bind (f i)) ih).map (Tree.ask key p)

private theorem bit (f : ι → Bool) : Limited f := by
  intro w
  refine ⟨max (w false) (w true),fun i => ?_⟩
  cases f i
  · exact Nat.le_max_left _ _
  · exact Nat.le_max_right _ _

private def first (b : Bool) (r : Coins) : Coins
  | 0 => b
  | i+1 => r (i+1)

private theorem by_first (f : Coins → α) (r : ι → Coins)
    (h : ∀ b, Limited (fun i => f (first b (r i)))) : Limited (fun i => f (r i)) := by
  have same (s : Coins) : first (s 0) s = s := by funext j; cases j <;> rfl
  simpa only [same] using (bit (fun i => r i 0)).diagonal (g := fun i b => f (first b (r i))) h

private theorem machine (M : Machine) (a : Access) (t : Nat)
    (q : Fin M.states) (s : Cost.Stack → Bits) (r : ι → Coins) :
    Limited (fun i => steps M a t q s (r i)) := by
  induction t generalizing q s r with
  | zero => exact const _
  | succ t ih =>
    refine by_first (steps M a (t+1) q s) r ?_
    intro b
    simp only [steps,first]
    cases M.step q (fun i => (s i).head?) b with
    | halt => exact const _
    | move next change => exact ih next (fun i => edit (change i) (s i)) _
    | query next p =>
      by_cases bad : a = .readOnly ∧ p.isSome
      · simp only [if_pos bad]
        exact const _
      · simp only [if_neg bad]
        refine (pair _ (fun j => ih (next j) (fun | .key => [] | i => s i)
          (fun i => first b (r i) ∘ Nat.succ))).map (Tree.ask (s .key) p)

theorem ppt (A : Cost.PPT) (a : Cost.Access) (x : Bits) (r : ι → Coins) :
    Limited (fun i => ppt A a x (r i)) := machine _ _ _ _ _ r

theorem prove (P : Protocol) (n : Nat) (x : PublicInput) (w : Stdin) (r : ι → Coins) :
    Limited (fun i => P.prove n x w (r i)) := by
  unfold Protocol.prove exec
  exact (machine _ _ _ _ _ r).map (fun t => t.bind fun msg => .done (Code.decode Receipt msg))

end Limited
end Uxn.ZK.Proof.Oracles

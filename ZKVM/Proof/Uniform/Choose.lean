import ZKVM.Proof.Uniform.Total

/-!
Deferred decisions for two experiments with a shared adaptive
chooser. The continuation needs to be bounded only on messages
and tables the chooser can actually produce. The remaining tape
is counted independently at its exact residual length.
-/
namespace Uxn.ZK.Proof.Uniform
open RO

def Distance (n c u : Nat) (t : History) (f g : Oracle → Nat) :=
  Gap n (2^u*c) (tally u fun r => f ⟨r,t⟩) (tally u fun r => g ⟨r,t⟩)

variable {A : Type} {n c u q k : Nat} {f : Read A} {t : History}

def play (f : Read A) (x : A → Oracle → Nat) (g : Oracle) :=
  x (f g).1 (f g).2

theorem choose (a b : A → Oracle → Nat) (reads : Reads q f) (room : q+k ≤ u)
    (after : ∀ r v, k ≤ v →
      let out := f ⟨r,t⟩
      Distance n c v out.2.table (a out.1) (b out.1)) :
    Distance n c u t (play f a) (play f b) := by
  induction reads generalizing u t with
  | result x q => exact after (fun _ => false) u (by omega)
  | @query q key next _ ih =>
    cases hit : t.lookup key with
    | some z =>
      have found (r : Coins) : (bit key >>= next) ⟨r,t⟩ = next z ⟨r,t⟩ := by
        rw [View.run_bind]
        simp only [bit,Oracle.answer,hit]
      dsimp only at after
      simp only [Distance,play,found] at after ⊢
      exact ih z (by omega) after
    | none =>
      cases u with
      | zero => omega
      | succ u =>
        have found (z : Bool) (r : Coins) :
            (bit key >>= next) ⟨cons z r,t⟩ = next z ⟨r,(key,z)::t⟩ := by
          rw [View.run_bind]
          simp only [bit,Oracle.answer,hit]
          rfl
        have branch (z : Bool) :
            Distance n c u ((key,z)::t) (play (next z) a) (play (next z) b) := by
          apply ih z (by omega)
          intro r v le
          have h := after (cons z r) v le
          dsimp only at h
          rw [found] at h
          exact h
        have add := Gap.add (branch false) (branch true)
        rw [Distance,tally_next,tally_next,Nat.pow_succ,Nat.mul_two,Nat.add_mul]
        simp only [play,found]
        exact add

end Uxn.ZK.Proof.Uniform

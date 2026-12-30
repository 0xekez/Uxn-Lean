import ZKVM.Proof.Oracles.Games
import ZKVM.Proof.Oracles.Range
import ZKVM.Proof.Oracles.Simulation
import ZKVM.Proof.Uniform.Choose
import ZKVM.Proof.Protocol.Clock

/-! Lift equality of adaptive observations to the actual games, including
the uneven tape splits. The tape cut-off of an individual tree is allowed
to depend on all its keys. The bounded client has a common cut-off for
each security level, uniform in the private tapes of all participants. -/
namespace Uxn.ZK.Proof.Oracles
open Uniform
noncomputable section
variable {o : Service}

private theorem uniform {ι : Type} {f : ι → Tree Bool} (h : Limited f)
    {test : Tree Bool → Prop} (ht : ∀ i, test (f i))
    (law : ∀ t : Tree Bool, test t → ∃ m₀, ∀ m ≥ m₀,
      Game.wins m (t.eval o) = Game.wins m (t.eval reference)) :
    ∃ M, ∀ m ≥ M, ∀ i, Game.wins m ((f i).eval o) = Game.wins m ((f i).eval reference) := by
  classical
  let cut (t : Tree Bool) := if ok : test t then Classical.choose (law t ok) else 0
  obtain ⟨M,hi⟩ := h.bound cut
  refine ⟨M,fun m hm i => Classical.choose_spec (law (f i) (ht i)) m ?_⟩
  simpa only [cut,dif_pos (ht i)] using (hi i).trans hm

def EqualCounts (f g : Game) : Prop :=
  ∀ n, ∃ M, ∀ m ≥ M, Game.wins m (f n) = Game.wins m (g n)

theorem attack_counts (law : ReadExact o) (P : Protocol) (A : Forger) :
    EqualCounts (attack o P A) (attack reference P A) := by
  intro n
  have limited : Limited (attempt P A n) := by
    unfold attempt
    apply Limited.bind (Limited.ppt A .readOnly (Code.bits n) (fun c : Coins => c))
    exact fun _ => Limited.const _
  obtain ⟨M,h⟩ := uniform limited (attempt_read P A n) law
  refine ⟨2*M,fun m hm => ?_⟩
  have calcWins (u : Service) : Game.wins m (attack u P A n) =
      ∑ i ∈ Finset.range (2^(m/2)), Game.wins ((m+1)/2) ((attempt P A n i.testBit).eval u) :=
    RO.wins_split m (fun r c => (attempt P A n c).eval u r)
  rw [calcWins,calcWins]
  exact Finset.sum_congr rfl fun i _ => h _ (by omega) i.testBit

def FiniteParty (F : Party) :=
  ∀ n r, Limited (F n r)

theorem actual_finite (P : Protocol) : FiniteParty (actual P) :=
  fun n r => (Limited.prove P n r.input r.stdin id).map fun t =>
    t.bind fun z => Tree.done (z.map Code.bits)

theorem simulated_finite (M : Simulator) : FiniteParty (simulated M) :=
  fun n r =>
    (Limited.ppt M .simulation (Code.bits (n,r.input,r.output,r.input.steps)) id).map fun t =>
      t.bind fun msg => Tree.done (msg.map (Code.bits r.output ++ ·))

end
end Uxn.ZK.Proof.Oracles

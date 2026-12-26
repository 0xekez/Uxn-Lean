import ZKVM.Proof.Uniform.Game

/-!
For a fixed chooser only the lengths of its message and history
enter the bound. In particular the unary step field in the decoded
run is charged to the chooser, irrespective of its saved bytes.
-/
namespace Uxn.ZK.Proof.Uniform
open RO

def measure (w : Cost.PPT) (n v : Nat) (P : Producer) (s : Coins) (run : Run)
    (saved : ByteArray) (g : Oracle) :=
  tally v fun p => (evaluate w n run.input saved s (P n run p g)).toNat

def After (a w : Cost.PPT) (P Q : Producer) (n fee need : Nat) :=
  ∀ run saved, (Code.bits (run,saved)).length ≤ Protocol.limit a n →
    ∀ t : History, t.length ≤ Protocol.ticks a n →
      ∀ s u v, need ≤ u → need ≤ v → Distance (3*n) (2^v*fee) u t
        (measure w n v P s run saved) (measure w n v Q s run saved)

variable {a w : Cost.PPT} {P Q : Producer} {n c k m : Nat}

theorem After.trial (bound : After a w P Q n c k) (o : Protocol.ticks a n + k ≤ oracleBits m)
    (p : k ≤ produceBits m) (s r : Coins) :
    Gap (3*n) (2^oracleBits m * (2^produceBits m * c))
      (Uniform.trial a w n m P s r) (Uniform.trial a w n m Q s r) := by
  apply choose (continueWith w n (produceBits m) P s) (continueWith w n (produceBits m) Q s)
    (Reads.ppt a (Code.bits n) r) o
  intro z v le
  let out := selectRun a n r {tape := z}
  have len : out.2.table.length ≤ Protocol.ticks a n := by
    have h := (Reads.ppt a (Code.bits n) r).length {tape := z}
    simp only [List.length_nil,Nat.zero_add] at h
    exact h
  change Distance _ _ _ out.2.table (continueWith _ _ _ _ _ out.1) (continueWith _ _ _ _ _ out.1)
  unfold continueWith
  cases h : Code.decode (Run × ByteArray) out.1 with
  | none => exact Gap.same ..
  | some msg =>
    obtain ⟨run,saved⟩ := msg
    have ok := Protocol.ppt_limit a n r {tape := z} (Protocol.decoded h)
    exact bound run saved ok _ len s v _ le p

theorem After.wins (bound : After a w P Q n c k) (large : 4*(Protocol.ticks a n+k+1) ≤ m) :
    Int.natAbs (Game.wins m (distinguish a w P n) - Game.wins m (distinguish a w Q n)) *
      2^(3*n) ≤ 2^m * c := by
  have o : Protocol.ticks a n+k ≤ oracleBits m := by unfold oracleBits; omega
  have p : k ≤ produceBits m := by unfold produceBits; omega
  have gap := Gap.tally (m := observeBits m) fun s =>
    Gap.tally (m := chooseBits m) (bound.trial o p s)
  have sum : observeBits m + (chooseBits m + (oracleBits m + produceBits m)) = m := by
    unfold observeBits chooseBits oracleBits produceBits
    omega
  rw [count,count]
  have le := gap.abs
  rw [← Nat.mul_assoc (2^oracleBits m),← Nat.pow_add,← Nat.mul_assoc (2^chooseBits m),
    ← Nat.pow_add,← Nat.mul_assoc,← Nat.pow_add,sum] at le
  exact le

open private grows from ZKVM.Proof.RO.Split

theorem close (a w : Cost.PPT) (P Q : Producer)
    (bound : ∃ e n₀, ∀ n ≥ n₀, ∃ k, After a w P Q n (n^e) k) :
    Game.Close (distinguish a w P) (distinguish a w Q) := by
  intro d
  obtain ⟨e,n₀,late⟩ := bound
  refine ⟨max n₀ (2^(max (e+d) 6)),fun n ge => ?_⟩
  obtain ⟨k,ok⟩ := late n (by omega)
  refine ⟨4*(Protocol.ticks a n+k+1),fun m large => ?_⟩
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (3*n))
  rw [Nat.mul_right_comm]
  apply le_trans (Nat.mul_le_mul_right _ (ok.wins large))
  rw [Nat.mul_assoc,← Nat.pow_add]
  exact Nat.mul_le_mul_left _ ((grows _ n (by omega)).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))

end Uxn.ZK.Proof.Uniform

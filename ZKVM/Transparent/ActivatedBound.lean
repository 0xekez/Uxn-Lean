import ZKVM.Transparent.Order

/-! Apply the complete-frame experiment to the actual serialized
interaction and combine both halves of the game's finite tape. -/
namespace Uxn.ZK.Proof.Accounting
open RO Oracles Code

variable {n q Q : Nat} {r : Protocol.Rule n} {f : Read Bool}

private theorem single (guard : Guard Q n 2 (fun g => Closed (3*n) g → r.Faithful g))
    (le : (3*n+1)*q ≤ Q) (reads : Reads q f)
    (failure : ∀ h, (f h).1 = true → ¬ r.Faithful (f h).2.table) :
    ∃ k, ∀ m ≥ k, Game.wins m (fun c => (f {tape := c}).1) * 2^n ≤ 2^m * (Q*2) := by
  obtain ⟨u,count,replay,k,equal⟩ := completeFrames (3*n) reads
  obtain ⟨w,fee,wp,fc,risk,safe⟩ := guard
  refine ⟨max k Q,fun m large => ?_⟩
  rw [equal m (by omega)]
  have bad (c : Coins) (win : (u {tape := c}).1 = true) :
      2^n*w ≤ risk.score (u {tape := c}).2.table := by
    by_contra! low
    obtain ⟨closed,back⟩ := replay {tape := c} (Closed.empty _)
    have len := count.length {tape := c}
    have stop := failure (u {tape := c}).2
    rw [back] at stop
    exact stop win (safe _ ((show (u {tape := c}).2.table.length ≤ (3*n+1)*q by
      simpa using len).trans le) low closed)
  have cap := risk.bound (count.weaken le) [] m _ (by simp) (by omega) bad
  rw [risk.empty,Nat.zero_add] at cap
  apply Nat.le_of_mul_le_mul_right _ wp
  rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc Q,Nat.mul_comm 2 w]
  exact cap.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ fc))

private theorem limited (a : Forger) (n : Nat) : Limited (interaction a n) := by
  let run := fun t : Oracles.Tree (Option Bits) =>
    (show Read Bool from t.run reference >>= decideClaim a n)
  have same : interaction a n = fun c => run (ppt a .readOnly (bits n) c) := by
    funext c
    have eq : (ppt a .readOnly (bits n) c).run reference = a.eval .readOnly (bits n) c :=
      funext fun _ => ppt_eq ..
    simp only [run,eq,interaction]
  rw [same]
  exact (Limited.ppt a .readOnly (bits n) (fun c : Coins => c)).map run

theorem activated (a : Forger) (pos : 0 < n) (reads : ∀ c, Reads q (interaction a n c))
    (small : 5*((3*n+1)*q) ≤ 2^(2*n)) :
    ∃ k, ∀ m ≥ k, Game.wins m (forgery (Universal.system Universal.execution Universal.uxn.argument) a n) * 2^n ≤
      2^m * (((3*n+1)*q)*2) := by
  classical
  let Q := (3*n+1)*q
  obtain ⟨rule,reject⟩ := failure a pos
  let ok := fun f : Read Bool => Reads q f ∧ ∀ h, (f h).1 = true → ¬ rule.Faithful (f h).2.table
  have bound (f : Read Bool) (h : ok f) :=
    single (integrity rule pos small) le_rfl h.1 h.2
  have valid (c : Coins) : ok (interaction a n c) := ⟨reads c,reject c⟩
  let cut (f : Read Bool) := if h : ok f then (bound f h).choose else 0
  obtain ⟨K,cap⟩ := (limited a n).bound cut
  refine ⟨2*K,fun m large => ?_⟩
  rw [outcome_eq]
  unfold Interaction.outcome
  rw [wins_split m
    (fun r c => (interaction a n c {tape := r}).1),Finset.sum_mul]
  have each (c : Coins) :
      Game.wins ((m+1)/2) (fun r => (interaction a n c {tape := r}).1) * 2^n ≤
      2^((m+1)/2)*(Q*2) := by
    apply (bound _ (valid c)).choose_spec
    have h := cap c
    rw [show cut (interaction a n c) = _ from dif_pos (valid c)] at h
    omega
  refine (Finset.sum_le_sum (fun i _ => each i.testBit)).trans ?_
  rw [Finset.sum_const,Finset.card_range,Nat.nsmul_eq_mul,← Nat.mul_assoc,← Nat.pow_add,
    show m/2+(m+1)/2 = m by omega]

end Uxn.ZK.Proof.Accounting

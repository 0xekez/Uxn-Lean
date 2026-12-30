import ZKVM.Transparent.ActivatedBound
import ZKVM.Transparent.Fresh

/-! Explicit security of the seeded prover. Each frame in the auxiliary
experiment costs at most 3n extra reads. The experiment never changes
which bit is returned to the actual forger or verifier. -/
namespace Uxn.ZK.Transparent.Expanded
open Proof.Oracles
open Proof.Protocol (limit ticks)
open Proof.Accounting
open Code (bits)

theorem binding (A : Forger) {n q : Nat} (pos : 0 < n)
    (le : forgeryQueries n A ≤ q) (small : 5*((3*n+1)*q) ≤ 2^(2*n)) :
    ∃ k, ∀ m ≥ k, Game.wins m (forgery system A n) * 2^n ≤
      2^m * (((3*n+1)*q)*2) := by
  obtain ⟨P,_,eq,_,_⟩ := programs
  obtain ⟨k,h⟩ := attack_counts indexed_readExact P (player A) n
  have calls (c : Coins) : Proof.RO.Reads q (interaction (player A) n c) := by
    apply (wire_reads _ _ pos c).weaken
    have len : (bits n).length = n+1 := by change (List.replicate n true ++ [false]).length = _; simp
    simpa only [limit,ticks,len,player,forgeryQueries,Nat.add_assoc] using le
  obtain ⟨j,mass⟩ := activated (player A) pos calls small
  refine ⟨max k j,fun m hm => ?_⟩
  rw [forgery_eq,linked P eq,Transparent.forgery_eq,h m (by omega),attack_eq,eq]
  exact mass m (by omega)

open Proof.Compute (Poly)

private theorem polynomial_queries (A : Forger) :
    Poly id (fun n => 5*((3*n+1)*forgeryQueries n A)) := by
  have step : Poly id (fun n : Nat => (n+3)^A.degree) :=
    (Poly.base.add (.const 3)).pow _
  have half : Poly id (fun n : Nat => (n+1)/2) :=
    (Poly.base.add (.const 1)).mono fun _ => Nat.div_le_self _ _
  have frames : Poly id (fun n : Nat => 3*n+1) :=
    ((Poly.const 3).mul .base).add (.const 1)
  exact (Poly.const 5).mul (frames.mul
    (step.add (half.mul ((Poly.base.add (.const 1)).add step))))

open private grows from ZKVM.Proof.RO.Split in
theorem sound : Sound system := by
  intro A
  obtain ⟨d,p⟩ := polynomial_queries A
  apply Proof.RO.close_of_exponential (2*d) (max 2 (2^max (2*d) 6))
  intro n large
  have base : id n + 2 ≤ n^2 := by
    have := Nat.mul_le_mul_right n (show 2 ≤ n by omega)
    simp only [id,Nat.pow_two]
    omega
  have le : 5*((3*n+1)*forgeryQueries n A) ≤ n^(2*d) := by
    rw [Nat.pow_mul]
    exact (p n).trans (Nat.pow_le_pow_left base d)
  have small := le.trans ((grows _ n (by omega)).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show n ≤ 2*n by omega)))
  obtain ⟨k,h⟩ := binding A (by omega : 0 < n) le_rfl small
  exact ⟨k,fun m hm => (h m hm).trans (Nat.mul_le_mul_left _ (by omega))⟩

end Uxn.ZK.Transparent.Expanded

import ZKVM.Proof.RO.Guess
import ZKVM.Proof.RO.BlockBound
import ZKVM.Proof.RO.Stop

/-!
For a 3n-bit digest, a frame is a candidate preimage at time t
if more than 2n distinct bits were already read and all reads match.
Two such frames entail a large pair score at that time. This accounts
for an adversary choosing positions adaptively, even if it reads
conflicting bits later.
-/
namespace Uxn.ZK.Proof.RO.Block
open private cell from ZKVM.Proof.RO.PairScore
open private pairs listed from ZKVM.Proof.RO.BlockBound

def Matches (n : Nat) (t : History) (s : Bits) (d : Coins) :=
  2^(2*n) < (predicts s d).value (3*n) t

variable {s u : Bits} {t g : History} {d : Coins} {n Q : Nat}

theorem Matches.active (hit : Matches n t s d) : s ∈ frames t := by
  by_contra fresh
  unfold Matches at hit
  rw [prediction_cost fresh] at hit
  exact (Nat.not_lt_of_ge (Nat.two_pow_pos _)) hit

private theorem cell_bound (ne : s ≠ u) (d : Coins) (t : History) (i : Nat) :
    (predicts s d).point i t * (predicts u d).point i t ≤ 2 * (compare s u).point i t := by
  have diff : key s i ≠ key u i := fun eq => ne (key_injective eq).2
  simp only [predicts,compare,cell,if_neg diff]
  rcases t.lookup (key s i) with _|(_|_) <;>
    rcases t.lookup (key u i) with _|(_|_) <;> cases d i <;> decide

private theorem product_bound (ne : s ≠ u) (d : Coins) (t : History) (l : Nat) :
    (predicts s d).value l t * (predicts u d).value l t ≤ 2^l * (compare s u).value l t := by
  induction l with
  | zero => exact Nat.le_refl 1
  | succ l ih =>
    simp only [Coordinates.value,Nat.pow_succ']
    rw [Nat.mul_mul_mul_comm, Nat.mul_mul_mul_comm 2]
    exact Nat.mul_le_mul (cell_bound ne d t l) ih

private theorem pair_score (ne : s ≠ u) (a : Matches n t s d) (b : Matches n t u d) :
    2^n ≤ (compare s u).value (3*n) t := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (3*n))
  rw [← Nat.pow_add,show 3*n+n = 2*n+2*n by omega,Nat.pow_add]
  exact (Nat.mul_le_mul a.le b.le).trans (product_bound ne _ _ _)

def Clear (Q n : Nat) (g : History) :=
  ((comparisons Q (3*n)).risk.stop (2^n)).score g < 2^n

theorem Matches.unique (a : Matches n t s d) (b : Matches n t u d)
    (old : t <:+ g) (clean : Clear Q n g) : s = u := by
  by_contra ne
  refine Nat.not_le_of_lt clean (Risk.stopped old ?_)
  rcases listed ne a.active b.active with left|right
  · exact (pair_score ne a b).trans ((comparisons Q (3*n)).paid left)
  · exact (pair_score (Ne.symm ne) b a).trans ((comparisons Q (3*n)).paid right)

end Uxn.ZK.Proof.RO.Block

import ZKVM.Proof.RO.Guess
import ZKVM.Proof.RO.BlockBound
import ZKVM.Proof.RO.Stop

/-! A matching partial digest must name an active oracle frame. -/
namespace Uxn.ZK.Proof.RO.Block
def Matches (n : Nat) (t : History) (s : Bits) (d : Coins) :=
  2^(2*n) < (predicts s d).value (3*n) t

variable {s : Bits} {t : History} {d : Coins} {n : Nat}

theorem Matches.active (hit : Matches n t s d) : s ∈ frames t := by
  by_contra fresh
  unfold Matches at hit
  rw [prediction_cost fresh] at hit
  exact (Nat.not_lt_of_ge (Nat.two_pow_pos _)) hit

end Uxn.ZK.Proof.RO.Block

import ZKVM.Proof.RO.References
import ZKVM.Proof.RO.Interaction

/-!
Combine the cost of predicting an unfinished digest with the cost of
an ambiguous partial match. A single bound covers all occurrences
of all references in a play, including those made by the verifier.
-/
namespace Uxn.ZK.Proof.RO.References
variable {L Q n m : Nat} (a : References L)

def risk (Q n : Nat) : Risk Q (2^(2*n) * (2*Q*L) + 2^(2*n)*Q) :=
  (a.trials Q n).risk.add
    (((Block.comparisons Q (3*n)).risk.stop (2^n)).scale (2^(2*n)))

structure Good (Q n : Nat) (g : History) : Prop where
  clear : Block.Clear Q n g
  timely : ∀ {u t s d}, Cut u t g → d ∈ a.names u → Answered g s (3*n) d →
    Block.Matches n t s d

theorem good {g : History} (pos : 0 < n) (low : (a.risk Q n).score g < 2^(3*n)) :
    a.Good Q n g := by
  have eq : (a.risk Q n).score g = (a.trials Q n).risk.score g +
      2^(2*n) * ((Block.comparisons Q (3*n)).risk.stop (2^n)).score g := rfl
  rw [eq] at low
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a := 2^(2*n))
    rw [← Nat.pow_add,show 2*n+n = 3*n by omega]
    omega
  · intro u t s d cut name seen
    exact a.early cut name seen pos (Q := Q) (by omega)

theorem bound (play : Interaction) (reads : ∀ c, Reads Q (play c))
    (pos : 0 < n) (room : Q ≤ (m+1)/2)
    (fail : ∀ c r, (play c {tape := r}).1 = true → ¬ a.Good Q n (play c {tape := r}).2.table) :
    Game.wins m play.outcome * 2^n ≤ 2^m * (Q * (2*Q*L + Q)) := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (2*n))
  rw [Nat.mul_left_comm,← Nat.pow_add,show 2*n+n = 3*n by omega,
    Nat.mul_left_comm (2^(2*n)),Nat.mul_left_comm (2^(2*n)),Nat.mul_add (2^(2*n))]
  exact play.bound m _ reads (a.risk Q n)
    (fun c r win => Nat.le_of_not_lt fun lt => fail c r win (a.good pos lt)) room

end Uxn.ZK.Proof.RO.References

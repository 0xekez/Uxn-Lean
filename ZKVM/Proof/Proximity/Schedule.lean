import ZKVM.Proof.Proximity.Fold
import ZKVM.Proof.Proximity.Lines
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.Pi

/-! Binary domain indices and degree bounds for successive FRI folds. -/
namespace Uxn.ZK.Proof.Proximity

abbrev Position (b j : Nat) := Fin (j+(b+3)) → Bool
abbrev Tables (K : Type) (b : Nat) := ∀ j, Position b j → K

def degree (b j : Nat) := 2^j * 2^b - 1

theorem positions (b j : Nat) : Fintype.card (Position b j) = 2^j*(8*2^b) := by
  simp only [Position,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  rw [Nat.pow_add,Nat.pow_add,Nat.mul_comm (2^b)]

theorem degree_succ (b j : Nat) : degree b (j+1) = 2*degree b j+1 := by
  have pos := Nat.mul_pos (Nat.two_pow_pos j) (Nat.two_pow_pos b)
  unfold degree
  rw [Nat.pow_succ',Nat.mul_assoc]
  omega

end Uxn.ZK.Proof.Proximity

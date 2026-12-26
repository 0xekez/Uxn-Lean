import ZKVM.Proof.Protocol.Game

/-!
The random-oracle reduction to round-by-round interactive soundness.
The prover machine is unrestricted in this theorem. The actual PPT
forger, the verifier machine and the claimed statement all occur in
the specification's forgery game.
-/
namespace Uxn.ZK.Proof.Protocol
open Cost

theorem forgery_wins (p v : Machine) (degree n : Nat) {r : Rule n}
    (ok : Connects v degree n r) (pos : 0 < n) (a : Forger) (m : Nat)
    (room : budget a degree n ≤ (m+1)/2) :
    ZK.Game.wins m (forgery (System.ofMachines p v degree) a n) * 2^n ≤
      2^m * (budget a degree n * (10*budget a degree n + 1)) := by
  rw [Game.played a v degree n p]
  exact r.wins _ (Game.reads a v degree n) pos room (Game.fail a v degree n ok)

theorem sound (p v : Machine) (degree : Nat)
    (ready : ∀ n, 0 < n → ∃ r : Rule n, Connects v degree n r) :
    Sound (System.ofMachines p v degree) := by
  intro a
  apply RO.close_of_exponential (exponent a degree + (exponent a degree + 1)) 11
  intro n large
  obtain ⟨r,ok⟩ := ready n (by omega)
  refine ⟨2*budget a degree n,fun m room => ?_⟩
  refine (forgery_wins p v degree n ok (by omega) a m (by omega)).trans ?_
  have poly := polynomial a degree n (by omega)
  rw [Nat.pow_add,Nat.pow_succ n (exponent a degree)]
  refine Nat.mul_le_mul_left _ (Nat.mul_le_mul poly ?_)
  have := Nat.mul_le_mul_left (n^(exponent a degree)) large
  have := Nat.one_le_pow (exponent a degree) n (by omega)
  omega

end Uxn.ZK.Proof.Protocol

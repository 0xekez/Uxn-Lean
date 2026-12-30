import ZKVM.Transparent.Seeded

/-! Concrete forgery bounds at security parameter 128. -/
namespace Uxn.ZK.Transparent.Expanded

theorem rate128 (A : Forger) {degree bits lost : Nat} (d : A.degree ≤ degree)
    (split : 128 = bits+lost)
    (price : let q : Nat := 131^degree + 64*(129+131^degree)
             385*q*2 ≤ 2^lost) :
    ∃ k, ∀ m ≥ k, Game.wins m (forgery impl.val A 128) * 2^bits ≤ 2^m := by
  let q := 131^degree + 64*(129+131^degree)
  have cap : forgeryQueries 128 A ≤ q := by
    have le := Nat.pow_le_pow_right (by decide : 0 < 131) d
    unfold forgeryQueries
    exact Nat.add_le_add le (Nat.mul_le_mul_left _ (Nat.add_le_add_left le _))
  have fits : 5*(385*q) ≤ 2^256 := by
    have lt := Nat.pow_le_pow_right (by decide : 0 < 2) (show lost ≤ 128 by omega)
    change 385*q*2 ≤ 2^lost at price
    omega
  obtain ⟨k,h⟩ := binding A (by decide : 0 < 128) cap fits
  refine ⟨k,fun m hm => ?_⟩
  have le := (h m hm).trans (Nat.mul_le_mul_left _ price)
  rw [show (2:Nat)^128 = 2^bits*2^lost by rw [split,Nat.pow_add],← Nat.mul_assoc] at le
  exact Nat.le_of_mul_le_mul_right le (Nat.two_pow_pos _)

theorem sound128_d4 (A : Forger) (d : A.degree ≤ 4) :
    ∃ k, ∀ m ≥ k, Game.wins m (forgery impl.val A 128) * 2^84 ≤ 2^m :=
  rate128 A (lost := 44) d rfl (by decide)

theorem sound128_d5 (A : Forger) (d : A.degree ≤ 5) :
    ∃ k, ∀ m ≥ k, Game.wins m (forgery impl.val A 128) * 2^77 ≤ 2^m :=
  rate128 A (lost := 51) d rfl (by decide)

theorem sound128_d6 (A : Forger) (d : A.degree ≤ 6) :
    ∃ k, ∀ m ≥ k, Game.wins m (forgery impl.val A 128) * 2^70 ≤ 2^m :=
  rate128 A (lost := 58) d rfl (by decide)

theorem sound128_d7 (A : Forger) (d : A.degree ≤ 7) :
    ∃ k, ∀ m ≥ k, Game.wins m (forgery impl.val A 128) * 2^63 ≤ 2^m :=
  rate128 A (lost := 65) d rfl (by decide)

theorem sound128_d8 (A : Forger) (d : A.degree ≤ 8) :
    ∃ k, ∀ m ≥ k, Game.wins m (forgery impl.val A 128) * 2^56 ≤ 2^m :=
  rate128 A (lost := 72) d rfl (by decide)

theorem sound128_d9 (A : Forger) (d : A.degree ≤ 9) :
    ∃ k, ∀ m ≥ k, Game.wins m (forgery impl.val A 128) * 2^49 ≤ 2^m :=
  rate128 A (lost := 79) d rfl (by decide)

end Uxn.ZK.Transparent.Expanded

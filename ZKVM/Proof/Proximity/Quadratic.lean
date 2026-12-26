import ZKVM.Proof.Proximity.ReedSolomon
import Mathlib.Algebra.Polynomial.Div

/-!
The polynomial identity underlying binary FRI. Any monic quadratic
can be used for the projection, including a separable additive
polynomial in characteristic two.
-/
namespace Uxn.ZK.Proof.Proximity
open Polynomial
noncomputable section
variable {K : Type} [Field K] {p q u v : K[X]} {d : Nat}

def combine (q u v : K[X]) := u.comp q + X * v.comp q

theorem eval_combine (q u v : K[X]) (x : K) :
    (combine q u v).eval x = u.eval (q.eval x) + x * v.eval (q.eval x) := by
  simp [combine,eval_comp]

theorem combine_degree (hq : q.natDegree = 2) (hu : u.natDegree ≤ d) (hv : v.natDegree ≤ d) :
    (combine q u v).natDegree ≤ 2*d+1 := by
  have small (p : K[X]) (h : p.natDegree ≤ d) : (p.comp q).natDegree ≤ 2*d :=
    natDegree_comp_le.trans (by rw [hq]; omega)
  unfold combine
  refine (natDegree_add_le ..).trans (max_le ((small u hu).trans (Nat.le_succ _)) ?_)
  refine natDegree_mul_le.trans ?_
  rw [natDegree_X,Nat.add_comm]
  exact Nat.add_le_add_right (small v hv) _

private theorem affine (deg : p.natDegree ≤ 1) : p = C (p.coeff 0) + X * C (p.coeff 1) := by
  ext i
  cases i with
  | zero => simp
  | succ i =>
    rw [coeff_add,coeff_X_mul]
    cases i with
    | zero => simp
    | succ j => simp [coeff_eq_zero_of_natDegree_lt (show p.natDegree < j+1+1 by omega)]

private theorem append_degree (a : K) (hu : u.natDegree ≤ d) :
    (C a + X * u).natDegree ≤ d+1 := by
  refine (natDegree_add_le ..).trans (max_le (by simp) (natDegree_mul_le.trans ?_))
  rw [natDegree_X]
  omega

theorem decompose (monic : q.Monic) (hq : q.natDegree = 2) (deg : p.natDegree ≤ 2*d+1) :
    ∃ u v, u.natDegree ≤ d ∧ v.natDegree ≤ d ∧ p = combine q u v := by
  induction d generalizing p with
  | zero =>
    exact ⟨C (p.coeff 0),C (p.coeff 1),by simp,by simp,by simpa [combine] using affine deg⟩
  | succ d ih =>
    have rem := natDegree_modByMonic_lt p monic (by intro eq; simp [eq] at hq)
    rw [hq] at rem
    have small : (p /ₘ q).natDegree ≤ 2*d+1 := by
      rw [natDegree_divByMonic _ monic,hq]
      omega
    obtain ⟨f,g,hf,hg,rep⟩ := ih small
    let r := p %ₘ q
    refine ⟨C (r.coeff 0) + X * f,C (r.coeff 1) + X * g,append_degree _ hf,append_degree _ hg,?_⟩
    calc
      p = r + q * (p /ₘ q) := (modByMonic_add_div p q).symm
      _ = _ := by
        conv_lhs => rw [rep,affine (p := r) (Nat.le_of_lt_succ rem)]
        simp only [combine,add_comp,C_comp,mul_comp,X_comp]
        ring

end
end Uxn.ZK.Proof.Proximity

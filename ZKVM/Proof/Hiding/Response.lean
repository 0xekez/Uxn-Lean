import ZKVM.Proof.Hiding.Translate

/-!
Changing the low piece of a quotient by the splitter times p
changes the high piece by p. This holds directly for the additive
algorithm on three cosets, even before assuming valid constraints.
-/
namespace Uxn.ZK.Proof.Hiding
open Uxn.ZK.Proof.Additive Proximity Polynomial

variable {f : Binary} {d : Nat} {u : Cube f d} {b c : f.K}
    {p : f.K[X]} {v : Data f d} {m r : Additive.Table f.K d}

private theorem shiftedLow (hb : Apart u 0 b) (small : p.natDegree < 2^d)
    (diff : ∀ i, r.get i = m.get i + u.vanish (b-0) * p.eval (values u b i))
    (a : Additive.Table f.K d) (t : f.K) (i : VectorBits d) :
    (Additive.extend u 0 b a r t).get i = (Additive.extend u 0 b a m t).get i +
      u.vanish (t-0) * p.eval (values u t i) := by
  obtain ⟨z,_,deg,val⟩ := u.coset_poly 0
  have bound : (z*p).natDegree < 2*2^d := natDegree_mul_le.trans_lt (by omega)
  have split (x : f.K) (j : VectorBits d) :
      (z*p).eval (values u x j) = u.vanish (x-0) * p.eval (values u x j) := by
    rw [eval_mul,← val,constant]
  have fixed : move u 0 (z*p) a = a := by
    apply entries.injective
    funext j
    change (move _ _ _ a).get j = a.get j
    rw [moved,eval_mul,← val,values,add_sub_cancel_right,u.vanish_point,zero_mul,add_zero]
  have changed : move u b (z*p) m = r := by
    apply entries.injective
    funext j
    change (move _ _ _ m).get j = r.get j
    rw [moved,split,diff]
  have eq := shift (a := a) (b := m) hb bound t i
  rwa [fixed,changed,split] at eq

theorem response (hb : Apart u 0 b) (hc : Apart u 0 c) (bc : Apart u b c)
    (small : p.natDegree < 2^d)
    (diff : ∀ i, r.get i = m.get i + u.vanish (b-0) * p.eval (values u b i))
    (v : Data f d) (t : f.K) (i : VectorBits d) :
    ((quotient u b c v r).2 t).get i =
      ((quotient u b c v m).2 t).get i + p.eval (values u t i) := by
  have high (x : f.K) (out : Apart u 0 x) :
      move u x p (ratio u (Additive.extend u 0 b (v 0) m) v x) =
        ratio u (Additive.extend u 0 b (v 0) r) v x := by
    apply entries.injective
    funext j
    change (move _ _ _ _).get j = (ratio _ _ _ _).get j
    rw [moved,ratio,ratio,Table.get_build,Table.get_build,shiftedLow hb small diff]
    rw [add_sub_right_comm,add_div,mul_div_cancel_left₀ _ out]
  unfold quotient
  dsimp only
  rw [← high b hb,← high c hc]
  exact shift bc (by omega) t i

end Uxn.ZK.Proof.Hiding

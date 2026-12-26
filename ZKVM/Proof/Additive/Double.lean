import ZKVM.Proof.Additive.Coset

/-!
Double the degree capacity. Transfer each half to the target coset,
then interpolate linearly in the value of the vanishing polynomial.
This also allows the second half to serve as the random mask.
-/
namespace Uxn.ZK.Proof.Additive
open Proximity Polynomial

variable {f : Binary} {d : Nat} (u : Cube f d) (x y : f.K) (a b : Table f.K d)

def extend (t : f.K) : Table f.K d :=
  let low := transfer u x t a
  let high := transfer u y t b
  let z := u.vanish (t-x) / u.vanish (y-x)
  Table.build fun i => low.get i + z * (high.get i - low.get i)

variable {u x y}

theorem extension (sep : Apart u x y) : ∃ p, Both u x y a b p ∧
    ∀ t, Represents u t (extend u x y a b t) p := by
  obtain ⟨p,dp,hp⟩ := represent u x a
  obtain ⟨q,dq,hq⟩ := represent u y b
  obtain ⟨z,_,dz,zero⟩ := u.coset_poly x
  let delta := u.vanish (y-x)
  let r := p + (z * C delta⁻¹) * (q-p)
  have deg : r.natDegree < 2*2^d := by
    have fac : (z*C delta⁻¹).natDegree ≤ 2^d := (natDegree_mul_C_le ..).trans_eq dz
    have sub := (natDegree_sub_le q p).trans_lt (max_lt dq dp)
    exact lt_of_le_of_lt (natDegree_add_le ..)
      (max_lt (by omega) (lt_of_le_of_lt natDegree_mul_le (by omega)))
  have formula (t : f.K) (i : VectorBits d) :
      r.eval (values u t i) = p.eval (values u t i) +
        (u.vanish (t-x) / delta) * (q.eval (values u t i)-p.eval (values u t i)) := by
    simp only [r,eval_add,eval_mul,eval_C,eval_sub,← zero,constant,div_eq_mul_inv]
  refine ⟨r,⟨deg,?_,?_⟩,?_⟩
  · intro i
    have zeroAt : u.vanish (x-x) = 0 := by
      rw [sub_self]
      exact u.point_zero ▸ u.vanish_point (fun _ => false)
    rw [formula,zeroAt,zero_div,zero_mul,add_zero,hp]
  · intro i
    rw [formula,show u.vanish (y-x) / delta = 1 from div_self sep,one_mul,add_sub_cancel,hq]
  · intro t i
    rw [extend,Table.get_build,transfer_correct dp hp,transfer_correct dq hq,formula]

theorem extend_correct {a b : Table f.K d} {p : f.K[X]} (sep : Apart u x y)
    (ok : Both u x y a b p) (t : f.K) : Represents u t (extend u x y a b t) p := by
  obtain ⟨_,both,everywhere⟩ := extension a b sep
  rw [← Both.unique sep both ok]
  exact everywhere t

end Uxn.ZK.Proof.Additive

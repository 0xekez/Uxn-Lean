import ZKVM.Proof.Additive.Double

/-!
Evaluations of a quotient of degree less than 3M on three cosets
suffice to produce both of its pieces. The first piece agrees with
the quotient on the zero coset and with a fresh mask on a second
coset. The remaining piece is recovered on the second and third
cosets by division by nonzero constants.
-/
namespace Uxn.ZK.Proof.Additive
open Proximity Polynomial Constraint

abbrev Data (f : Binary) (d : Nat) := f.K → Table f.K d

variable {f : Binary} {d : Nat} (u : Cube f d)

def Encodes (data : Data f d) (p : f.K[X]) :=
  p.natDegree < 2*2^d ∧ ∀ t, Represents u t (data t) p

def ratio (v w : Data f d) (t : f.K) : Table f.K d :=
  let x := v t
  let y := w t
  let z := u.vanish (t-0)
  Table.build fun i => (x.get i - y.get i)/z

def quotient (b c : f.K) (q : Data f d) (mask : Table f.K d) : Data f d × Data f d :=
  let low := extend u 0 b (q 0) mask
  let high := ratio u low q
  (low,extend u b c (high b) (high c))

variable {u} {p q z : f.K[X]} {b c : f.K} {x y : Data f d}

theorem ratio_correct (out : Apart u 0 b) (split : ∀ t, z.eval t = u.vanish (t-0))
    (low : Represents u b (x b) p) (raw : Represents u b (y b) q)
    {r : f.K[X]} (eq : p-q = z*r) : Represents u b (ratio u x y b) r := by
  intro i
  rw [ratio,Table.get_build,low,raw,← eval_sub,eq,eval_mul,split,constant,mul_div_cancel_left₀ _ out]

theorem quotient_correct (mask : Table f.K d) (hb : Apart u 0 b) (hc : Apart u 0 c)
    (bc : Apart u b c) (mon : z.Monic) (deg : z.natDegree = 2^d)
    (split : ∀ t, z.eval t = u.vanish (t-0)) (small : q.natDegree < 3*2^d)
    (atZero : Represents u 0 (y 0) q) (atB : Represents u b (y b) q) (atC : Represents u c (y c) q) :
    ∃ p r, Encodes u (quotient u b c y mask).1 p ∧ Encodes u (quotient u b c y mask).2 r ∧
      q = p-z*r ∧ Represents u b mask p := by
  obtain ⟨p,ok,all⟩ := extension (y 0) mask hb
  have div : p-q = z*((p-q) /ₘ z) := by
    apply divisible (values_inj u 0) mon (deg.trans (Cube.card_bits _).symm)
      (by rw [Cube.card_bits]; exact Nat.two_pow_pos _)
    · intro i
      rw [split,values,add_zero,sub_zero,u.vanish_point]
    · intro i
      rw [eval_sub,← atZero,← ok.2.1,sub_self]
  have low : ((p-q) /ₘ z).natDegree < 2*2^d := by
    rw [natDegree_divByMonic _ mon,deg]
    have := (natDegree_sub_le p q).trans_lt (max_lt (ok.1.trans_le
      (Nat.mul_le_mul_right (2^d) (by decide : 2 ≤ 3))) small)
    omega
  have high : Both u b c (ratio u (extend u 0 b (y 0) mask) y b)
      (ratio u (extend u 0 b (y 0) mask) y c) ((p-q) /ₘ z) :=
    ⟨low,ratio_correct hb split (all b) atB div,ratio_correct hc split (all c) atC div⟩
  exact ⟨p,_,⟨ok.1,all⟩,⟨low,extend_correct bc high⟩,by rw [← div,sub_sub_cancel],ok.2.2⟩

end Uxn.ZK.Proof.Additive

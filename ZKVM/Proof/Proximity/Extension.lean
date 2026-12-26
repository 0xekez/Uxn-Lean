import ZKVM.Proof.Proximity.Binary
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-!
Start with δ = 1 in the binary field. Adjoin u with u² = u + δ,
then use δu in the doubled field. The high limb of t²+t is always
t.im²+t.im, so it cannot be δ. This constructs arbitrary widths
without a table of primitive polynomials.
-/
namespace Uxn.ZK.Proof.Proximity.Binary

abbrev Double (f : Binary) := QuadraticAlgebra f.K f.delta 1

instance (f : Binary) : Fact (∀ t : f.K, t^2 ≠ f.delta + 1*t) := ⟨f.nonroot⟩

def limbs (f : Binary) : VectorBits (f.width+f.width) ≃ f.Double :=
  (Fin.appendEquiv _ _).symm.trans
    ((Equiv.prodCongr f.encode f.encode).trans (QuadraticAlgebra.equivProd f.delta 1).symm)

theorem limbs_add (f : Binary) (x y : VectorBits (f.width+f.width)) :
    f.limbs (xorBits x y) = f.limbs x + f.limbs y := by
  apply QuadraticAlgebra.ext
  · exact f.additive (x ∘ Fin.castAdd f.width) (y ∘ Fin.castAdd f.width)
  · exact f.additive (x ∘ Fin.natAdd f.width) (y ∘ Fin.natAdd f.width)

theorem high (f : Binary) (t : f.Double) : t^2 ≠ ⟨0,f.delta⟩ + 1*t := by
  intro eq
  apply f.nonroot t.im
  have same := congrArg QuadraticAlgebra.im eq
  rw [pow_two,QuadraticAlgebra.im_mul,mul_comm t.im t.re,f.cancel,zero_add,one_mul,
    one_mul,QuadraticAlgebra.im_add] at same
  rw [pow_two,one_mul]
  exact same

def double (f : Binary) : Binary where
  K := f.Double
  field := inferInstance
  eq := inferInstance
  width := f.width+f.width
  encode := f.limbs
  additive := f.limbs_add
  delta := ⟨0,f.delta⟩
  nonroot := f.high

def tower : Nat → Binary
  | 0 => base
  | i+1 => (tower i).double

theorem tower_width (i : Nat) : (tower i).width = 2^i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [tower,double]; dsimp only; rw [ih,Nat.pow_succ,Nat.mul_two]

end Uxn.ZK.Proof.Proximity.Binary

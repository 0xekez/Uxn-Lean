import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic

/-!
A binary finite field with an executable bit representation. The
distinguished element has no Artin–Schreier preimage, so it can be
used for the next quadratic extension.
-/
namespace Uxn.ZK.Proof.Proximity

abbrev VectorBits (m : Nat) := Fin m → Bool

def xorBits {m : Nat} (x y : VectorBits m) : VectorBits m := fun i => xor (x i) (y i)

structure Binary where
  K : Type
  field : Field K
  eq : DecidableEq K
  width : Nat
  encode : VectorBits width ≃ K
  additive : ∀ x y, encode (xorBits x y) = encode x + encode y
  delta : K
  nonroot : ∀ t : K, t^2 ≠ delta + 1*t

attribute [instance] Binary.field Binary.eq

namespace Binary

theorem cancel (f : Binary) (x : f.K) : x + x = 0 := by
  obtain ⟨v,rfl⟩ := f.encode.surjective x
  have twice (y : VectorBits f.width) : xorBits y y = fun _ => false := by
    ext i
    simp [xorBits]
  have zero := (f.additive (fun _ => false) (fun _ => false)).symm
  rw [twice] at zero
  rw [← f.additive,twice]
  exact add_left_cancel (zero.trans (add_zero _).symm)

noncomputable instance finite (f : Binary) : Fintype f.K :=
  Fintype.ofEquiv _ f.encode

theorem card (f : Binary) : Fintype.card f.K = 2^f.width := by
  rw [← Fintype.card_congr f.encode,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]

private def bit : VectorBits 1 ≃ ZMod 2 where
  toFun x := if x 0 then 1 else 0
  invFun t _ := t == 1
  left_inv x := by
    funext i
    rw [Fin.eq_zero i]
    change ((if x 0 then (1 : ZMod 2) else 0) == 1) = x 0
    cases x 0 <;> decide
  right_inv := by decide

def base : Binary where
  K := ZMod 2
  field := inferInstance
  eq := inferInstance
  width := 1
  encode := bit
  additive x y := by
    change (if xor (x 0) (y 0) then (1 : ZMod 2) else 0) =
      (if x 0 then 1 else 0) + (if y 0 then 1 else 0)
    cases x 0 <;> cases y 0 <;> decide
  delta := 1
  nonroot := by decide

end Binary
end Uxn.ZK.Proof.Proximity

import ZKVM.Proof.View.Clear

/-! A pair of dependent permutations gives a reversible coupling on a product. -/
namespace Uxn.ZK.Proof.View

private def combine {A B : Type} (f : A → Equiv.Perm B) (e : B → Equiv.Perm A) :
    Equiv.Perm (A × B) where
  toFun x := let y := f x.1 x.2; (e y x.1,y)
  invFun x := let a := (e x.2).symm x.1; (a,(f a).symm x.2)
  left_inv := by rintro ⟨a,b⟩; simp
  right_inv := by rintro ⟨a,b⟩; simp

end Uxn.ZK.Proof.View

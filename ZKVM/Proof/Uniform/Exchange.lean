import ZKVM.Proof.Uniform.Tags

/-! Writing a finite interval leaves every other tape position unchanged. -/
namespace Uxn.ZK.Proof.Uniform
open Proximity View

variable {m a d : Nat}

private theorem inject (a d : Nat) : Function.Injective (fun i : Fin d => a+i.val) :=
  fun _ _ eq => Fin.ext (Nat.add_left_cancel eq)

private theorem within (ok : a+d ≤ m) (i : Fin d) : a+i.val < m := by omega

noncomputable def interval (a d : Nat) (ok : a+d ≤ m) : Lens (VectorBits m) (VectorBits d) :=
  coordinates (fun i => a+i.val) (inject a d) (within ok)

theorem outside (ok : a+d ≤ m) {j : Nat} (free : j < a ∨ a+d ≤ j)
    (x : VectorBits m) (y : VectorBits d) :
    tape ((interval a d ok).put x y) j = tape x j :=
  unchanged _ (inject a d) (within ok) x y (fun i => by omega)

end Uxn.ZK.Proof.Uniform

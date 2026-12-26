import ZKVM.Proof.Constraint.Outside

/-! Use exclusive-or to address translated columns in both grids. -/
namespace Uxn.ZK.Proof.Proximity.Cube
open Constraint
variable {f : Binary} {d m s : Nat}

def slice (u : Cube f m) (le : d ≤ m) : Cube f d where
  point i := u.point (extend m i)
  inj := by
    intro x y eq
    funext j
    have bit := congrFun (u.inj eq) (j.castLE le)
    simpa [extend,j.isLt] using bit
  add x y := by
    rw [← u.add]
    apply congrArg u.point
    funext i
    by_cases h : i.val < d <;> simp [extend,xorBits,h]

theorem cancel_bits (a i : VectorBits d) : xorBits (xorBits i a) a = i := by
  funext j
  simp [xorBits]

def flip (a : VectorBits d) : Equiv.Perm (VectorBits d) where
  toFun i := xorBits i a
  invFun i := xorBits i a
  left_inv := cancel_bits a
  right_inv := cancel_bits a

def translate (u : Cube f d) (c : f.K) (a : Fin s → VectorBits d) : Grid (VectorBits d) f.K s where
  points i := u.point i + c
  injective := fun _ _ eq => u.inj (add_right_cancel eq)
  slot j := flip (a j)
  offset j := u.point (a j)
  shift j i := (congrArg (· + c) (u.add i (a j))).trans (add_right_comm ..)

theorem outside_coset (u : Cube f m) {c : f.K} (out : ∀ i, c ≠ u.point i)
    (le : d ≤ m) (i : VectorBits m) (t : VectorBits d) :
    u.point i ≠ (u.slice le).point t + c := by
  intro eq
  apply out (xorBits (extend m t) i)
  rw [u.add,eq]
  change c = u.point (extend m t) + (u.point (extend m t) + c)
  rw [← add_assoc,f.cancel,zero_add]

theorem away (u : Cube f m) {c : f.K} (out : ∀ i, c ≠ u.point i)
    (le : d ≤ m) (i : VectorBits m) : (u.slice le).vanish (u.point i-c) ≠ 0 := by
  intro zero
  obtain ⟨t,eq⟩ := (u.slice le).vanish_only zero
  exact u.outside_coset out le i t (sub_eq_iff_eq_add.mp eq)

theorem card_bits (d : Nat) : Fintype.card (VectorBits d) = 2^d := by
  simp [VectorBits]

end Uxn.ZK.Proof.Proximity.Cube

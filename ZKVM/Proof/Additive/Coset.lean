import ZKVM.Proof.Additive.Transform

/-! A vanishing polynomial is constant on each translate of the
interpolation space. Distinct cosets have distinct constants. -/
namespace Uxn.ZK.Proof.Additive
open Proximity Polynomial

variable {f : Binary} {d : Nat} (u : Cube f d) {x y : f.K}

theorem additive (x y : f.K) : u.vanish (x+y) = u.vanish x + u.vanish y := by
  induction d generalizing x y with
  | zero => rfl
  | succ d ih => rw [Cube.vanish,Cube.project_add,ih,Cube.vanish,Cube.vanish]

theorem constant (t x : f.K) (i : VectorBits d) :
    u.vanish (values u t i-x) = u.vanish (t-x) := by
  rw [values,add_sub_assoc,additive,u.vanish_point,zero_add]

def Apart (x y : f.K) := u.vanish (y-x) ≠ 0

variable {u}

theorem Apart.flip (h : Apart u x y) : Apart u y x := by
  have neg (z : f.K) : -z = z := neg_eq_of_add_eq_zero_left (f.cancel z)
  simpa only [Apart,sub_eq_add_neg,neg,add_comm y x] using h

theorem Apart.separate (h : Apart u x y) (i j : VectorBits d) :
    values u x i ≠ values u y j := by
  intro eq
  apply h
  rw [← constant u y x j,← eq,values,add_sub_cancel_right,u.vanish_point]

theorem apart_of_ne (u : Cube f d) (ne : ∀ i j, values u x i ≠ values u y j) : Apart u x y := by
  intro bad
  obtain ⟨i,eq⟩ := u.vanish_only bad
  exact ne i (fun _ => false) (by rw [values,values,u.point_zero,zero_add,← eq,sub_add_cancel])

def Both (u : Cube f d) (x y : f.K) (a b : Table f.K d) (p : f.K[X]) :=
  p.natDegree < 2*2^d ∧ Represents u x a p ∧ Represents u y b p

theorem Both.unique {a b : Table f.K d} {p q : f.K[X]} (h : Apart u x y)
    (hp : Both u x y a b p) (hq : Both u x y a b q) : p = q := by
  let nodes : Bool × VectorBits d → f.K :=
    fun p => values u (if p.1 then y else x) p.2
  have inj : Function.Injective nodes := by
    rintro ⟨b,i⟩ ⟨c,j⟩ eq
    cases b <;> cases c
    · exact congrArg (false,·) (values_inj u x eq)
    · exact (h.separate _ _ eq).elim
    · exact (h.separate _ _ eq.symm).elim
    · exact congrArg (true,·) (values_inj u y eq)
  have size : Fintype.card (Bool × VectorBits d) = 2*2^d := by
    rw [Fintype.card_prod,Fintype.card_bool,Cube.card_bits]
  refine Constraint.unique inj (hp.1.trans_eq size.symm) (hq.1.trans_eq size.symm) ?_
  rintro ⟨side,i⟩
  cases side
  · exact (hp.2.1 i).symm.trans (hq.2.1 i)
  · exact (hp.2.2 i).symm.trans (hq.2.2 i)

end Uxn.ZK.Proof.Additive

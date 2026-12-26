import ZKVM.Proof.Additive.Table

/-!
One layer of an additive transform. Break a polynomial into two
parts A and B in the projected coordinate Q, so its value at x
is A(Q(x)) + x·B(Q(x)). Recover A and B by interpolation on pairs.
-/
namespace Uxn.ZK.Proof.Additive
open Proximity Polynomial

variable {f : Binary} {d : Nat} (u : Cube f (d+1)) (c : f.K)

def project := Cube.project u.delta

def base (lo slope : Table f.K d) :=
  Table.build fun i => lo.get i - values u c (Cube.push false i) * slope.get i

def slope (lo hi : Table f.K d) :=
  Table.build fun i => (hi.get i - lo.get i) / u.delta

def expand (a b : Table f.K d) (side : Bool) :=
  Table.build fun i => a.get i + values u c (Cube.push side i) * b.get i

theorem other (i : VectorBits d) :
    values u c (Cube.push true i) = values u c (Cube.push false i) + u.delta := by
  rw [values,values,u.other,add_right_comm]

theorem delta_ne : u.delta ≠ 0 := by
  intro eq
  have bad := congrFun (u.inj ((u.other (fun _ => false)).trans (by rw [eq,add_zero]))) 0
  simp [Cube.push] at bad

theorem collapse (i : VectorBits d) (side : Bool) :
    project u (values u c (Cube.push side i)) = values u.drop (project u c) i := by
  cases side with
  | false => exact Cube.project_add ..
  | true =>
    rw [other,project,Cube.project_add]
    change _ + u.delta * (u.delta + u.delta) = _
    rw [f.cancel,mul_zero,add_zero]
    exact Cube.project_add ..

variable {u c} {p a b : f.K[X]} {lo hi x y : Table f.K d}

def Maps (u : Cube f (d+1)) (p a b : f.K[X]) :=
  ∀ t : f.K, p.eval t = a.eval (project u t) + t * b.eval (project u t)

theorem split (map : Maps u p a b) (ok : Represents u c (.pair lo hi) p) :
    Represents u.drop (project u c) (base u c lo (slope u lo hi)) a ∧
    Represents u.drop (project u c) (slope u lo hi) b := by
  have low (i : VectorBits d) : lo.get i =
      a.eval (values u.drop (project u c) i) +
        values u c (Cube.push false i)*b.eval (values u.drop (project u c) i) := by
    have eq := ok (Cube.push false i)
    rw [Table.get_pair,map,collapse] at eq
    exact eq
  have high (i : VectorBits d) : hi.get i =
      a.eval (values u.drop (project u c) i) +
        (values u c (Cube.push false i)+u.delta)*b.eval (values u.drop (project u c) i) := by
    have eq := ok (Cube.push true i)
    rw [Table.get_pair,map,collapse,other] at eq
    exact eq
  have recover : Represents u.drop (project u c) (slope u lo hi) b := by
    intro i
    rw [slope,Table.get_build,low,high,div_eq_iff (delta_ne _)]
    ring
  refine ⟨fun i => ?_,recover⟩
  rw [base,Table.get_build,low,recover,add_sub_cancel_right]

theorem join (map : Maps u p a b) (low : Represents u.drop (project u c) x a)
    (high : Represents u.drop (project u c) y b) :
    Represents u c (.pair (expand u c x y false) (expand u c x y true)) p := by
  intro i
  obtain ⟨⟨side,j⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (d+1) => Bool)).surjective i
  change (Table.pair _ _).get (Cube.push side j) = p.eval (values u c (Cube.push side j))
  rw [Table.get_pair,map,collapse]
  cases side <;> simp only [Bool.false_eq_true,↓reduceIte,expand,Table.get_build,low j,high j]

end Uxn.ZK.Proof.Additive

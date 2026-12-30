import ZKVM.Proof.Universal.Checker.Grid
import ZKVM.Transparent.Offsets

/-! The two points in every binary fibre differ by the same field
element. Compute its inverse once per layer and tabulate the lower
endpoints by windows so the table need not span the entire layer. -/
namespace Uxn.ZK.Transparent.Fibre
open Proof.Universal Proof.Universal.Geometry Proof.Proximity
variable {f : Binary} {m : Nat} (s : Cube f (m+1))

@[noinline] private def lows :=
  Offsets.prepare (f := f) fun x => s.point (Cube.push false x)

private theorem low_eq (x : VectorBits m) :
    Offsets.get (f := f) (lows s) x = s.point (Cube.push false x) := by
  apply Offsets.get_prepare
  intro i j
  rw [← s.add,Cube.push_xor]
  rfl

variable (c h j : Nat) (le : j < h+1) (w : Fri.Point (j+1) → Scalar c h) (z : Scalar c h)

private def source : Cube (FieldAt c h) (j+3+1) :=
  (Proof.Constraint.domain c 0 (h+1)).atLevel (j+1) le

@[noinline] def reduce : Fri.Cached (Scalar c h) (j+3) :=
  let s := source c h j le
  let xs := lows s
  let inv := s.delta⁻¹
  ⟨fun x =>
    let a := w (Cube.push false x)
    let b := w (Cube.push true x)
    a + (z-Offsets.get (f := FieldAt c h) xs x)*((b-a)*inv)⟩

private theorem slot (x : Fri.Point j) (b : Bool) :
    ((layers c h).project j le).slot x b = Cube.push b x := by
  apply List.ofFn_injective
  rw [Checker.slot c le,List.ofFn_succ]
  simp [Cube.push]

theorem reduce_eq :
    (reduce c h j le w z).get = ((layers c h).project j le).reduce w z := by
  funext x
  have pts : (layers c h).points (j+1) = (source c h j le).point := dif_pos le
  simp only [reduce,low_eq,Projection.reduce,Projection.interpolate,slot,pts,Cube.other,
    add_sub_cancel_left,div_eq_mul_inv]

end Uxn.ZK.Transparent.Fibre

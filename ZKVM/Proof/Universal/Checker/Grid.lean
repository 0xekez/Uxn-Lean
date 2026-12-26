import ZKVM.Proof.Universal.Checker.Path

/-! Addresses follow the actual domain projection, dropping the
leading bit at each step. The grid is the constraint domain, one
projection below the cube used to instantiate the binary field. -/
namespace Uxn.ZK.Proof.Universal.Checker
open Geometry Proximity Compute Arithmetic
open private smaller from ZKVM.Proof.Proximity.Domain
open private Folding.same Folding.smaller_slot Folding.mpr_eq from ZKVM.Proof.Folding.Slots

abbrev projection (c : Nat) {h j : Nat} (le : j < h+1) :=
  (layers c h).project j le

theorem slot (c : Nat) {h j : Nat} (le : j < h+1) (x : Fri.Point j) (side : Bool) :
    List.ofFn ((projection c le).slot x side) = side :: List.ofFn x := by
  let s := (Constraint.domain c 0 (h+1)).atLevel (j+1) le
  let eq : j+1+(0+3) = j+(0+3)+1 := by omega
  refine Eq.trans (congrArg List.ofFn (Folding.same (q := smaller eq s) ?_ ?_ ?_ x side))
    (Folding.smaller_slot eq s x side)
  · exact dif_pos (show j+1 ≤ h+1 from le)
  · simp only [layers,FriSupport.ofCube,dif_pos le.le]
    rw [Cube.atLevel,dif_neg le.ne]
  · simp only [projection,layers,FriSupport.ofCube]
    exact (Folding.mpr_eq _ _).trans ((Folding.mpr_eq _ _).trans (Folding.mpr_eq _ _))

theorem follows {n c h k l s : Nat} (v : Circuit n c h k l s) : Follows v.plan := by
  intro j lt x
  let r := projection c lt
  have eq := slot c lt (r.slots x).1 (r.slots x).2
  rw [show r.slot (r.slots x).1 (r.slots x).2 = x from r.slots.symm_apply_apply _] at eq
  apply List.ofFn_injective
  rw [List.ofFn_succ] at eq
  exact (List.cons.inj eq).2.symm

variable {I : Type} {u : Env I} {c h j : I → Nat}
    {x : (i : I) → Fri.Point (j i)}
    {a b z : (i : I) → Scalar (c i) (h i)}

theorem address (c : I → Nat) (lt : ∀ i, j i < h i+1)
    (addr : Computes u (fun i => List.ofFn (x i))) (side : Bool) :
    Computes u (fun i => List.ofFn ((projection (c i) (lt i)).slot (x i) side)) :=
  (addr.cons side).congr fun i => (slot (c i) (lt i) (x i) side).symm

theorem point (pc : Count u c) (ph : Count u h) (pj : Count u j) (le : ∀ i, j i ≤ h i+1)
    (addr : Computes u (fun i => List.ofFn (x i))) :
    Value u (fun i => FieldAt (c i) (h i))
      (fun i => (layers (c i) (h i)).points (j i) (x i)) := by
  have space := Uxn.ZK.Proof.Domain.domain pc (Count.const u 0) ph.succ
  have ready := Arithmetic.field pc (Count.const u 0) ph.succ.succ
  refine ((space.level ready ph.succ pj le).point ready.width addr).eq ?_
  intro i
  simp only [layers,FriSupport.ofCube,dif_pos (le i)]

theorem interpolate (pc : Count u c) (ph : Count u h) (pj : Count u j) (lt : ∀ i, j i < h i+1)
    (addr : Computes u (fun i => List.ofFn (x i)))
    (left : Value u (fun i => FieldAt (c i) (h i)) a)
    (right : Value u (fun i => FieldAt (c i) (h i)) b)
    (scalar : Value u (fun i => FieldAt (c i) (h i)) z) :
    Value u (fun i => FieldAt (c i) (h i))
      (fun i => (projection (c i) (lt i)).interpolate (x i) (a i) (b i) (z i)) := by
  have ready := Arithmetic.field pc (Count.const u 0) ph.succ.succ
  have low := point pc ph pj.succ lt (address c lt addr false)
  have high := point pc ph pj.succ lt (address c lt addr true)
  exact left.add (ready.mul (scalar.sub low) (ready.div (right.sub left) (high.sub low)))

end Uxn.ZK.Proof.Universal.Checker

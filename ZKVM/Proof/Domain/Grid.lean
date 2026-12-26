import ZKVM.Proof.Domain.Levels
import ZKVM.Proof.Constraint.Layout

/-! Instantiate the domain routines for the statement parameters. -/
namespace Uxn.ZK.Proof.Domain
open Proximity Compute Arithmetic

private theorem lower {f : Binary} {m d : Nat} (h : m = d+1) (s : Cube f m) (x : f.K) :
    Cube.lower h s x = Cube.project ((axes s).headD 0) x := by
  subst m
  rw [axes_cons]
  rfl

variable {I : Type} {e : Env I} {n b h j : I → Nat}
    (pn : Count e n) (pb : Count e b) (ph : Count e h)

theorem extra {f : I → Binary} (w : Width e f) (height : Count e h)
    (spare : ∀ i, h i < (f i).width) :
    Value e f (fun i => Cube.extra (spare i)) := by
  apply Value.bits w
  intro J d a k access idx
  refine (idx.eq (height.pull access)).congr fun u => ?_
  simp only [Cube.extra,Equiv.symm_apply_apply,List.cons.injEq,and_true]
  apply Bool.eq_iff_iff.mpr
  simp [Fin.ext_iff]

include pn pb ph

theorem top : Space e (fun i => Proximity.field (n i) (b i) (h i))
    (fun i => Proximity.initial (n i) (b i) (h i)) :=
  Space.initial (Arithmetic.field pn pb ph).width (ph.add (pb.add (Count.const e 3))) _

theorem level (pj : Count e j) (le : ∀ i, j i ≤ h i) :
    Space e (fun i => Proximity.field (n i) (b i) (h i))
      (fun i => (Proximity.initial (n i) (b i) (h i)).atLevel (j i) (le i)) :=
  (top pn pb ph).level (Arithmetic.field pn pb ph) ph pj le

theorem domain : Space e (fun i => Proximity.field (n i) (b i) (h i+1))
    (fun i => Constraint.domain (n i) (b i) (h i)) :=
  level pn pb ph.succ ph (fun _ => Nat.le_succ _)

theorem subspace : Space e (fun i => Proximity.field (n i) (b i) (h i+1))
    (fun i => Constraint.subspace (n i) (b i) (h i)) :=
  (domain pn pb ph).slice (Arithmetic.field pn pb ph.succ).width (ph.add pb).pred
    (fun _ => Constraint.fits ..)

theorem outside : Value e (fun i => Proximity.field (n i) (b i) (h i+1))
    (fun i => Constraint.outside (n i) (b i) (h i)) := by
  have f := Arithmetic.field pn pb ph.succ
  have dim := ph.succ.add (pb.add (Count.const e 3))
  have x := extra f.width dim (fun i => spare (n i) (b i) (h i+1))
  have first := Known.head (top pn pb ph.succ) f.width (fun i => by simp)
  refine (f.mul x (x.add first)).eq ?_
  intro i
  rw [Constraint.outside,lower]
  rfl

end Uxn.ZK.Proof.Domain

import ZKVM.Proof.Universal.Engine
import ZKVM.Proof.Universal.WordTransform
import ZKVM.Proof.Universal.Streaming.WordPoint

/-! Keep normalized coefficients in two trees per trace column. -/
namespace Uxn.ZK.Proof.Universal.Streaming
open Proximity Geometry Circuit Transform Uxn.ZK.Proof.Additive

variable {c h k l : Nat}

abbrev Setup (c h : Nat) := Mix (Scalar c h) (Constraint.dim 0 (h+1))
abbrev Pair (c h : Nat) := Cells c h × Cells c h
abbrev Coefficients (c h k : Nat) := Vector (Pair c h) k

def coefficients (p : Setup c h) (t : PrivateRows c h k) (m : Fin k → Cells c h) :
    Coefficients c h k :=
  Stripe.generate fun j => (wordForward p.left (materializeColumn (t j)),
    wordForward p.right (m j))

def transform (p : Setup c h) (a : Pair c h) (j : Label) : Cells c h :=
  let v := p.targets.get j
  normalizedInverse v.2 v.1 a.1 a.2

/-- The dense table only occurs in the proof. -/
def dense (p : Setup c h) (u : Coefficients c h k) : Storage c h k :=
  Vector.ofFn fun i => Table.build (transform p u[i.val])

theorem dense_eq (p : Setup c h) (t : PrivateRows c h k) (m : Fin k → Cells c h) :
    dense p (coefficients p t m) = Engine.encode p t m := by
  simp only [dense,coefficients,Engine.encode,Stripe.generate_eq,Vector.getElem_ofFn,wordFreeze_eq,wordForward_eq]
  rfl

def join (x : Coefficients c h k) (y : Coefficients c h l) : Coefficients c h (k+l) :=
  Vector.ofFn (Fin.append x.get y.get)

theorem dense_join (p : Setup c h) (x : Coefficients c h k) (y : Coefficients c h l) :
    dense p (join x y) = together (dense p x) (dense p y) := by
  have eq (i : Fin (k+l)) :
      Table.build (transform p (Fin.append x.get y.get i)) =
        Fin.append (dense p x).get (dense p y).get i := by
    cases i using Fin.addCases <;> simp [dense,Vector.get] <;> rfl
  apply Vector.ext
  intro i hi
  rw [dense,together,Vector.getElem_ofFn,Vector.getElem_ofFn,join,Vector.getElem_ofFn,eq]

def projected (p : Setup c h) (u : Coefficients c h k) (i : Point h) : Vector (Scalar c h) k :=
  let t := p.targets.get (select i)
  let path := PointPlan.path t.1 (localIndex i)
  Stripe.generate fun j => PointPlan.wordRead t.2 path u[j.val].1 u[j.val].2

theorem projected_get (p : Setup c h) (u : Coefficients c h k) (i : Point h) (j : Fin k) :
    (projected p u i)[j.val] = board (dense p u) j i := by
  simp only [projected,Stripe.generate_eq,Vector.getElem_ofFn,PointPlan.wordRead_eq,PointPlan.read_eq,
    board,dense,Table.get_build,transform]

end Uxn.ZK.Proof.Universal.Streaming

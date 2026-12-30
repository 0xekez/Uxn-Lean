import ZKVM.Proof.Segmented.Coefficients
import ZKVM.Proof.Universal.Scale.Finish

/-! Gather every requested opening of one column while it is decoded.
The logical matrix `x.unpack` occurs only in types and proofs. -/

namespace Uxn.ZK.Proof.Segmented
open Proximity Universal Universal.Geometry Universal.Streaming Universal.Transform
open Uxn.ZK.Proof.Additive
open private WideColumn.machine WideColumn.Gather.run WideColumn.Gather.exactAt WideColumn.retain
  WideColumn.Image.atIndex from ZKVM.Proof.Universal.Scale.Gather
variable {c h k : Nat} (p : Setup c h) (x : Columns c h k)

namespace Gather

private abbrev PathAt (c h : Nat) := Scalar c h × PointPlan.Path (Scalar c h) (Constraint.dim 0 (h+1))

private def plan (i : Point h) : PathAt c h :=
  let t := p.targets.get (select i)
  (t.2, PointPlan.path t.1 (localIndex i))

private def cell (q : PathAt c h) (u : Pair c h) : Scalar c h :=
  PointPlan.wordRead q.1 q.2 u.1 u.2

private theorem cell_eq (j : Fin k) (i : Point h) :
    cell (plan p i) (x.get j) = board (dense p x.unpack) j i := by
  simp only [cell,plan,PointPlan.wordRead_eq,PointPlan.read_eq,
    board,dense,Table.get_build,transform,Columns.unpack_get,Vector.getElem_ofFn]

@[noinline] private def many {m : Nat} (plans : Vector (PathAt c h) m) (u : Pair c h) :
    Vector (Scalar c h) m :=
  Vector.ofFn fun i => cell plans[i.val] u

@[noinline] private def allAt (indices : Array (Point h)) :
    Vector (Vector (Scalar c h) indices.size) k :=
  if (Proximity.required c 0 (h+1+1)-1).log2+1 = 9 then
    Stripe.generate fun j =>
      let u := x.get j
      WideColumn.retain c h indices (WideColumn.Gather.run (WideColumn.machine c h) p u.1 u.2)
  else
    let plans := Vector.ofFn fun i : Fin indices.size => plan p indices[i.val]
    Stripe.generate fun j => many plans (x.get j)

private theorem allAt_get (indices : Array (Point h)) (i : Fin indices.size) (j : Fin k) :
    (allAt p x indices)[j.val][i.val] = board (dense p x.unpack) j indices[i.val] := by
  unfold allAt
  split
  · simp only [WideColumn.retain,Stripe.generate_eq,Vector.getElem_ofFn,
      board,dense,Table.get_build,transform,Columns.unpack_get]
    erw [Vector.getElem_ofFn]
    exact WideColumn.Gather.exactAt (WideColumn.machine c h) p (x.get j).1 (x.get j).2
      (select indices[i.val]) (localIndex indices[i.val])
  · simp only [many,Stripe.generate_eq,Vector.getElem_ofFn]
    exact cell_eq p x j indices[i.val]

private def openings (requests : List Address) (position : Nat) : List (Opening p x.unpack) :=
  let indices := (requests.filterMap fun a =>
    if a.position = position then some (resize (h+4) a.index) else none).toArray
  if indices.isEmpty then [] else
  let rows := allAt p x indices
  List.ofFn fun i : Fin indices.size =>
    ⟨indices[i.val],Vector.ofFn fun j => rows[j.val][i.val],by
      intro j
      rw [Vector.getElem_ofFn]
      exact allAt_get p x indices i j⟩

private def project (i : Point h) : Vector (Scalar c h) k :=
  let q := plan p i
  Stripe.generate fun j => cell q (x.get j)

private theorem project_eq (i : Point h) (j : Fin k) :
    (project p x i)[j.val] = board (dense p x.unpack) j i := by
  simp only [project,Stripe.generate_eq,Vector.getElem_ofFn,cell_eq]

private abbrev Rows := Std.HashMap Nat (Opening p x.unpack)

/-- Even an absent coordinate can be evaluated from the packed columns.
The lookup table only saves work on the requested paths. -/
private def lookup (rows : Rows p x) (i : Point h) : Vector (Scalar c h) k :=
  match rows[(Adjacent.index (h := h+4) i).val]? with
  | some o => if Adjacent.index (h := h+4) o.point = Adjacent.index (h := h+4) i then
      o.cells
    else project p x i
  | none => project p x i

private theorem lookup_eq (rows : Rows p x) (i : Point h) :
    (lookup p x rows i).get = fun j => board (dense p x.unpack) j i := by
  funext j
  change (lookup p x rows i)[j.val] = _
  unfold lookup
  split
  · rename_i o _
    split
    · rename_i eq
      have same : o.point = i := (Adjacent.order (h+4)).symm.injective eq
      rw [o.exactAt,same]
    · exact project_eq ..
  · exact project_eq ..

end Gather

end Uxn.ZK.Proof.Segmented

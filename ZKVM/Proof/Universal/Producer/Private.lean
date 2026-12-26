import ZKVM.Proof.Universal.Producer.Gates
import ZKVM.Proof.Universal.Producer.Rows

/-! Generate the three committed matrices and the scalar FRI word.
The matrix after the memory challenge is computed on the extended
source, so that challenge cannot influence the first commitment. -/
namespace Uxn.ZK.Proof.Universal.Producer
open Compute Uxn.ZK.Proof.Stream Geometry Arithmetic
open Uxn.ZK.Proof.Additive (Label label board cache extendAll)
variable {I : Type} {e : Source I} {u : Env I} {n c h k l s : I → Nat}

theorem Grid.expanded (p : Grid e u c h) (num : Count u k)
    {x : (i : I) → Fin (k i) → DataAt (c i) (h i)} (tables : Cache e u c h x) :
    Batch.Matrix e (F c h) (fun i j => Geometry.expand (x i j)) := by
  refine (p.collect num tables).eq fun i => ?_
  funext j a
  simp only [Geometry.expand,board,cache,Vector.getElem_ofFn]

variable {v : Circuits n c h k l s} {t : Witness c h k l} {r : Randomness c h k l s}

theorem Gates.encoded (p : Gates e u v) (d : Shape e u n c h k l s)
    {a z : (i : I) → Scalar (c i) (h i)}
    (alpha : Value u (F c h) a) (mix : Value u (F c h) z)
    {x : (i : I) → Fin (k i+l i) → DataAt (c i) (h i)}
    (tables : Cache e u c h x)
    {m : (i : I) → Fin (s i) → Cells (c i) (h i)}
    (mask : Bank e u c h m) :
    Columns e c h (fun i => k i+l i) s
      (fun i => Geometry.encoded ((v i).gates (a i)) (z i) (x i) (m i)) := by
  refine ⟨d.expanded (d.base.add d.aux) tables,?_⟩
  intro b
  cases b
  · refine d.expanded d.shifts
      (x := fun i j => (solve ((v i).gates (a i)) (z i) (x i) (m i) j).1) ?_
    intro J y w f j link sub access idx t
    exact ((p.pull link access).solved (d.pull link sub access) (alpha.pull access) (mix.pull access)
      (x := fun i => x (f i)) (r := fun i => m (f i))
      (tables.pull link access) (mask.pull link access) j idx t).1
  · refine d.expanded d.shifts
      (x := fun i j => (solve ((v i).gates (a i)) (z i) (x i) (m i) j).2) ?_
    intro J y w f j link sub access idx t
    exact ((p.pull link access).solved (d.pull link sub access) (alpha.pull access) (mix.pull access)
      (x := fun i => x (f i)) (r := fun i => m (f i))
      (tables.pull link access) (mask.pull link access) j idx t).2

theorem Gates.actual (p : Gates e u v) (d : Shape e u n c h k l s)
    (input : Assignment e u t) (mat : Material e u c h k l s r)
    {a z : (i : I) → Scalar (c i) (h i)}
    (alpha : Value u (F c h) a) (mix : Value u (F c h) z) :
    Columns e c h (fun i => k i+l i) s
      (fun i => Producer.actual (v i) (t i) (r i) (a i) (z i)) := by
  have aux := input.after id a (Link.id _) d.params (Compute.Access.id _) alpha
  have rows := Batch.Matrix.append input.before aux
  simp only [Producer.actual,together_eq,materialize_eq,Geometry.prove]
  exact p.encoded d alpha mix (d.extend rows (mat.masks d.toGrid d.base)) mat.quotient

theorem privateMatrices (p : Gates e u v) (d : Shape e u n c h k l s)
    (input : Assignment e u t) (mat : Material e u c h k l s r) : Private e u v t r where
  base := d.prepare d.base input.before mat.base
  aux g a link sub access alpha := by
    have q := d.pull link sub access
    exact q.prepare q.aux (input.after g a link sub access alpha) (mat.pull link access).aux
  pieces g a z link sub access alpha mix := by
    have q := d.pull link sub access
    have m := mat.pull link access
    have cols := (p.pull link access).actual q (input.pull link access) m alpha mix
    exact cols.pack q.toGrid q.shifts (q.blind m)
  top g a z bits link sub access alpha mix data := by
    have q := d.pull link sub access
    have m := mat.pull link access
    have cols := (p.pull link access).actual q (input.pull link access) m alpha mix
    have sum := cols.weighted q.toGrid (q.base.add q.aux) q.shifts data
    simp only [Fri.buffer_eq]
    exact (q.blind m).combine sum sub (fun _ _ _ _ x y => x.add y)

end Uxn.ZK.Proof.Universal.Producer

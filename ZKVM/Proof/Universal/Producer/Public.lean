import ZKVM.Proof.Universal.Producer.Private

/-! Simulated rows are built from masked zeros. The simulator
generates each missing low quotient on the same coset as its sampled
high piece, then subtracts the aggregate from the sampled FRI word. -/
namespace Uxn.ZK.Proof.Universal.Producer
open Compute Uxn.ZK.Proof.Stream Geometry Arithmetic
open Uxn.ZK.Proof.Additive (Label label values board cache extendAll localIndex select)
open Constraint (subspace outside)

section
variable {n c h k l s : Nat} (v : Circuit n c h k l s) (a z : Scalar c h)
    (x : Fin (k+l) → DataAt c h) (r : Fin s → DataAt c h)

def completeLow (j : Fin s) : DataAt c h := fun t =>
  Additive.Table.build fun i =>
    (rawGroup (v.gates a) z x j t).get i + (subspace c 0 (h+1)).vanish (t-0) * (r j t).get i

open private same moved from ZKVM.Proof.Board.Recover in
theorem completeLow_eq (j : Fin s) :
    Geometry.expand (completeLow v a z x r j) =
      Privacy.low (v.gates a) z (board (cache x)) (board (cache r)) j := by
  funext i
  have point : (grid c v.slots).publicPoint i =
      values (subspace c 0 (h+1)) (label c 0 (h+1) (select i)) (localIndex i) :=
    (Additive.value_eq c i).symm
  have read (u : Fin (k+l)) : board (cache x) u ((grid c v.slots).shift j i) =
      (x u (label c 0 (h+1) (select i))).get (Proximity.Cube.flip (v.slots j) (localIndex i)) := by
    change board (cache x) u (Proximity.xorBits i (Proximity.Cube.extend _ (v.slots j))) = _
    rw [Hiding.read_cache,Hiding.read,same,moved]
    rfl
  simp only [Privacy.low,point,read,Geometry.expand,completeLow,Additive.Table.get_build,
    rawGroup,Vector.getElem_ofFn,Hiding.read_cache,Hiding.read,div_eq_mul_inv]
  change _ = _ * ((subspace c 0 (h+1)).vanish (_ - outside c 0 (h+1)))⁻¹ +
    (subspace c 0 (h+1)).vanish (_ - 0) * _
  rw [Additive.constant,Additive.constant]

end

variable {I : Type} {e : Source I} {u : Env I} {n c h k l s : I → Nat}
    {v : Circuits n c h k l s} {r : Randomness c h k l s}
    {a z : (i : I) → Scalar (c i) (h i)}

theorem Gates.lower (p : Gates e u v) (d : Shape e u n c h k l s)
    (alpha : Value u (F c h) a) (mix : Value u (F c h) z)
    {x : (i : I) → Fin (k i+l i) → DataAt (c i) (h i)}
    (tables : Cache e u c h x)
    {m : (i : I) → Fin (s i) → DataAt (c i) (h i)}
    (high : Cache e u c h m) :
    Batch.Matrix e (F c h) (fun i =>
      Privacy.low ((v i).gates (a i)) (z i) (board (cache (x i))) (board (cache (m i)))) := by
  refine Batch.Matrix.eq (d.expanded d.shifts
    (x := fun i => completeLow (v i) (a i) (z i) (x i) (m i)) ?_)
      (fun i => funext fun _ => completeLow_eq ..)
  intro J y w f j link sub access idx t
  have q := d.pull link sub access
  have gate := (p.pull link access).residual q (alpha.pull access) (mix.pull access)
    (x := fun i => x (f i)) (tables.pull link access) j idx t
  have upper := high f j link sub access idx t
  have scale := q.space.vanish q.ready ((q.offset t).sub q.ready.zero)
  refine Batch.Stored.build (Batch.Column.combine gate upper sub ?_)
  intro K b g y keys _ l h
  exact l.add ((q.ready.pull keys).mul (scale.pull keys) h)

theorem Material.blanks (m : Material e u c h k l s r) (d : Shape e u n c h k l s) :
    Batch.Matrix e (F c h) (fun i => board (Privacy.blanks (r i))) :=
  d.prepare (d.base.add d.aux) (d.empty (d.base.add d.aux)) (m.masks d.toGrid d.base)

theorem Gates.fakeRows (p : Gates e u v) (d : Shape e u n c h k l s)
    (mat : Material e u c h k l s r) (alpha : Value u (F c h) a) (mix : Value u (F c h) z)
    (bits : I → Bits) :
    Columns e c h (fun i => k i+l i) s
      (fun i => (fake (v i) (r i) (a i) (z i) (bits i)).columns) := by
  simp only [fake,Privacy.draw_eq]
  have tables := d.extend (d.empty (d.base.add d.aux)) (mat.masks d.toGrid d.base)
  have high := d.high mat.quotient
  refine ⟨mat.blanks d,?_⟩
  intro b
  cases b
  · exact p.lower d alpha mix tables high
  · exact d.collect d.shifts high

theorem publicMatrices (p : Gates e u v) (d : Shape e u n c h k l s)
    (mat : Material e u c h k l s r) {bits : I → Bits} (data : Computes u bits) :
    Public e u v r bits where
  base := by
    refine Batch.Matrix.collect d.params d.dim d.rows d.base d.ready.width ?_
    intro J a w f j link sub access idx
    exact ((mat.blanks d).pull link).column sub (d.ready.width.pull access)
      (fun i => Fin.castAdd (l (f i)) (j i)) idx
  aux := by
    refine Batch.Matrix.collect d.params d.dim d.rows d.aux d.ready.width ?_
    intro J a w f j link sub access idx
    exact ((mat.blanks d).pull link).column sub (d.ready.width.pull access)
      (fun i => Fin.natAdd (k (f i)) (j i)) ((d.base.pull access).add idx)
  pieces g a z link sub access alpha mix := by
    have q := d.pull link sub access
    have m := mat.pull link access
    have cols := (p.pull link access).fakeRows q m alpha mix (bits ∘ g)
    have sum := cols.weighted q.toGrid (q.base.add q.aux) q.shifts (data.pull access)
    refine cols.pack q.toGrid q.shifts ?_
    simp only [fake,Privacy.draw_eq] at sum ⊢
    exact (q.blind m).combine sum sub (fun _ _ _ _ x y => x.sub y)
  top g a z link sub access _ _ := by
    simp only [fake,Privacy.draw_eq]
    exact (d.pull link sub access).blind (mat.pull link access)

end Uxn.ZK.Proof.Universal.Producer

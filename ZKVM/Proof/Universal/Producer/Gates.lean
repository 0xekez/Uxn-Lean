import ZKVM.Proof.Universal.Producer.Contract
import ZKVM.Proof.Universal.Producer.Tables

/-! Machine interfaces for the application. Gate evaluation runs on
one coset at a time so a large public prefix can be supplied as a
transformed stream. Re-reading that prefix for each row would violate
the linear-span budget. -/
namespace Uxn.ZK.Proof.Universal.Producer
open Compute Uxn.ZK.Proof.Stream Geometry Proximity Arithmetic
open Uxn.ZK.Proof.Additive (Label label values unit)
variable {I : Type} {n c h k l s : I → Nat}

def evaluate {n c h k l s : Nat} (v : Circuit n c h k l s) (j : Fin s)
    (a z : Scalar c h) (t : Label) (w : Circuit.PrivateRows c h (k+l)) (x : Geometry.Row h) :=
  fold z ((v.gates a).run j (values (Constraint.subspace c 0 (h+1))
    (label c 0 (h+1) t) x) (fun i => w i x) (fun i => w i (Cube.flip (v.slots j) x)))

def Gates (e : Source I) (u : Env I) (v : Circuits n c h k l s) :=
  ∀ ⦃J : Type⦄ ⦃b : Source J⦄ ⦃w : Env J⦄ (g : J → I) (j : (i : J) → Fin (s (g i)))
    (a z : (i : J) → Scalar (c (g i)) (h (g i))),
    Link e b g → Params b w → Compute.Access u w g → Count w (fun i => (j i).val) →
    Value w (F (c ∘ g) (h ∘ g)) a → Value w (F (c ∘ g) (h ∘ g)) z →
    ∀ (t : Label) (m : (i : J) → Circuit.PrivateRows (c (g i)) (h (g i)) (k (g i)+l (g i))),
      Batch.Matrix b (F (c ∘ g) (h ∘ g)) m →
      Batch.Column b (F (c ∘ g) (h ∘ g))
        (fun i => evaluate (v (g i)) (j i) (a i) (z i) t (m i))

structure Assignment (e : Source I) (u : Env I) (t : Witness c h k l) : Prop where
  before : Batch.Matrix e (F c h) (fun i => (t i).before)
  after : ∀ {J : Type} {b : Source J} {w : Env J} (g : J → I)
    (a : (i : J) → Scalar (c (g i)) (h (g i))),
    Link e b g → Params b w → Compute.Access u w g → Value w (F (c ∘ g) (h ∘ g)) a →
    Batch.Matrix b (F (c ∘ g) (h ∘ g)) (fun i => (t (g i)).after (a i))

variable {J : Type} {e : Source I} {b : Source J} {u : Env I} {w : Env J} {g : J → I}
    {v : Circuits n c h k l s} {t : Witness c h k l}

theorem Assignment.pull (p : Assignment e u t) (link : Link e b g) (acc : Compute.Access u w g) :
    Assignment b w (fun i => t (g i)) where
  before := p.before.pull link
  after f a l q r := p.after (g ∘ f) a (link.trans l) q (acc.trans r)

theorem Gates.pull (p : Gates e u v) (link : Link e b g) (acc : Compute.Access u w g) :
    Gates b w (fun i => v (g i)) := by
  intro K y z f j a x l q r
  exact p (g ∘ f) j a x (link.trans l) q (acc.trans r)

namespace Gates
variable (p : Gates e u v) (d : Shape e u n c h k l s)
    {a z : (i : I) → Scalar (c i) (h i)}
    (alpha : Value u (F c h) a) (mix : Value u (F c h) z)
    {x : (i : I) → Fin (k i+l i) → DataAt (c i) (h i)}
    (tables : Cache e u c h x)
    {r : (i : I) → Fin (s i) → Cells (c i) (h i)}
include p d alpha mix tables

theorem residual (j : (i : I) → Fin (s i)) (idx : Count u (fun i => (j i).val)) (t : Label) :
    Batch.Stored e (F c h) (fun i =>
      rawGroup ((v i).gates (a i)) (z i) (x i) (j i) (label (c i) 0 (h i+1) t)) := by
  have column := p id j a z (Link.id _) d.params (Compute.Access.id _) idx alpha mix t _
    (d.slice (d.base.add d.aux) tables t)
  have den := d.ready.inv (d.space.vanish d.ready ((d.offset t).sub d.outside))
  refine Batch.Stored.build (column.map d.params ?_)
  intro K y f i access _ value
  refine ((d.ready.pull access).mul value (den.pull access)).eq fun i => ?_
  simp only [evaluate,Vector.getElem_ofFn]
  rfl

theorem solved (mask : Bank e u c h r) (j : (i : I) → Fin (s i))
    (idx : Count u (fun i => (j i).val)) (t : Label) :
    Batch.Stored e (F c h) (fun i =>
      (solve ((v i).gates (a i)) (z i) (x i) (r i) (j i)).1 (label (c i) 0 (h i+1) t)) ∧
    Batch.Stored e (F c h) (fun i =>
      (solve ((v i).gates (a i)) (z i) (x i) (r i) (j i)).2 (label (c i) 0 (h i+1) t)) := by
  have zero := p.residual d alpha mix tables j idx (fun _ => false)
  simp only [Additive.no_label] at zero
  exact Batch.Stored.quotient (v := fun i => rawGroup ((v i).gates (a i)) (z i) (x i) (j i))
    d.params d.ready d.space (d.offset (unit 0)) (d.offset (unit 1)) (d.offset t)
    zero (p.residual d alpha mix tables j idx (unit 0))
    (p.residual d alpha mix tables j idx (unit 1))
    (mask id j (Link.id _) d.params (Compute.Access.id _) idx)

end Gates
end Uxn.ZK.Proof.Universal.Producer

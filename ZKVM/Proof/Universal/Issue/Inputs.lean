import ZKVM.Proof.Universal.Issue.State
import ZKVM.Proof.Universal.Producer.Contract

/-! Machine parameters and the polynomial space bound for a scalar
tower. The full table and the public label can be long streams. -/
namespace Uxn.ZK.Proof.Universal
open Compute Uxn.ZK.Proof.Stream Protocol Geometry

namespace Producer
variable {I J : Type} {e : Source I} {a : Source J} {u : Env I} {z : Env J}
    {n c h k l s : I → Nat}

structure Locations (e : Source I) (u : Env I) (v : Circuits n c h k l s) : Prop where
  slot : ∀ {J : Type} {d : Source J} {w : Env J} (g : J → I) (j : (i : J) → Fin (s (g i))),
    Link e d g → Params d w → Compute.Access u w g → Count w (fun i => (j i).val) →
    Stream.Produces d (fun i => List.ofFn ((v (g i)).slots (j i)))

theorem Locations.pull {v : Circuits n c h k l s} {f : J → I}
    (p : Locations e u v) (link : Link e a f) (access : Compute.Access u z f) :
    Locations a z (fun i => v (f i)) where
  slot g j l q k := p.slot (f ∘ g) j (link.trans l) q (access.trans k)

theorem Locations.ofLayout {v : Circuits n c h k l s} (p : Checker.Layout e u v) :
    Locations e u v := ⟨p.slot⟩

end Producer

namespace Issue

structure Inputs {I : Type} (e : Source I) (u : Env I) (p : I → Job) : Prop where
  shape : Producer.Shape e u (fun i => (p i).n) (fun i => (p i).c) (fun i => (p i).h)
    (fun i => (p i).k) (fun i => (p i).l) (fun i => (p i).s)
  label : Stream.Produces e (fun i => (p i).label)
  places : Producer.Locations e u (fun i => (p i).circuit)

namespace Inputs
variable {I J : Type} {e : Source I} {a : Source J} {u z : Env I} {p : I → Job}
    (d : Inputs e u p)
include d

theorem pull {f : J → I} (l : Link e a f) : Inputs a (u.map f) (fun i => p (f i)) :=
  ⟨d.shape.pull l (d.shape.params.pull l) (Compute.Access.map _ _),
    d.label.pull l,d.places.pull l (Compute.Access.map _ _)⟩

theorem change (sub : Params e z) (b : Compute.Access u z id) : Inputs e z p :=
  ⟨d.shape.pull (Link.id _) sub b,d.label,d.places.pull (Link.id _) b⟩

theorem fold : Count u (fun i => FriSupport.foldExtra (p i).n 0 ((p i).h+1)) :=
  d.shape.dim.sub ((Count.const _ 2).mul d.shape.security)

theorem samples : Count u (fun i => 4*(p i).n) := (Count.const _ 4).mul d.shape.security

theorem sample : Count u (fun i => FriSupport.extra (p i).n 0 ((p i).h+1)) :=
  (d.shape.dim.mul d.samples).sub d.shape.saltWidth

theorem depth : Count u (fun i => (p i).cap.depth) := d.shape.dim

theorem leaf : Count u (fun i => (p i).cap.leaf) :=
  (((d.shape.base.add d.shape.aux).add ((d.shape.shifts.mul (Count.const _ 2)).succ)).mul
    d.shape.ready.width).add d.shape.saltWidth

theorem extra : Count u (fun i => (p i).cap.extra) :=
  ((d.shape.ready.width.add d.shape.mix).add d.fold).add d.sample

theorem data : Count u (fun i => (p i).cap.data) := d.shape.ready.width.succ

open Rounds in
theorem space : Fits e.toClock (fun i => (p i).limit) := by
  have q := d.shape.params
  have n := (q.counter d.shape.security).poly
  have depth := (q.counter d.depth).poly
  have leaf := (q.counter d.leaf).poly
  have extra := (q.counter d.extra).poly
  have data := (q.counter d.data).poly
  have size : Fits e.toClock (fun i => gridSize (p i).cap) := by
    unfold gridSize
    apply d.shape.rows.mul
    with_reducible
      repeat' first | assumption | apply Poly.const | apply Poly.add | apply Poly.mul
  have labels := d.label.fits
  have id : Poly e.scale (fun i => (p i).cap.id) := depth
  have m := (q.counter d.shape.dim).poly
  have height := (q.counter d.shape.height).poly
  unfold Job.limit capacity room
  with_reducible
    repeat' first | assumption | apply Fits.const | apply Fits.add | apply Fits.left m |
      apply Fits.left (Poly.const _) | apply Fits.small (by assumption)

end Inputs
end Issue
end Uxn.ZK.Proof.Universal

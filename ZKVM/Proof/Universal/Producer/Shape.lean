import ZKVM.Proof.DrawMachine.Roles
import ZKVM.Proof.Universal.Privacy.Simulator

/-! Machine parameters for the universal prover and simulator.
The field capacity can grow independently of the security parameter.
The number of rows may be much larger than either count, since the
machine gets a linear allowance in the declared execution budget. -/
namespace Uxn.ZK.Proof.Universal.Producer
open Compute Uxn.ZK.Proof.Stream Geometry Proximity Arithmetic

structure Grid {I : Type} (e : Source I) (u : Env I) (c h : I → Nat) : Prop where
  params : Params e u
  capacity : Count u c
  height : Count u h
  rows : Fits e.toClock (fun i => 2^(h i+4))

structure Shape {I : Type} (e : Source I) (u : Env I) (n c h k l s : I → Nat)
    : Prop extends Grid e u c h where
  security : Count u n
  base : Count u k
  aux : Count u l
  shifts : Count u s

variable {I J : Type} {e : Source I} {a : Source J} {u : Env I} {z : Env J}
    {n c h k l s : I → Nat}

abbrev F (c h : I → Nat) := fun i => FieldAt (c i) (h i)

namespace Grid
variable (d : Grid e u c h)
include d

theorem pull {f : J → I} (l : Link e a f) (sub : Params a z) (access : Compute.Access u z f) :
    Grid a z (c ∘ f) (h ∘ f) :=
  ⟨sub,d.capacity.pull access,d.height.pull access,d.rows.comp f l.scale l.span⟩

theorem ready : Ready u (F c h) :=
  Arithmetic.field d.capacity (Count.const u 0) d.height.succ.succ

theorem dim : Count u (fun i => h i+4) := d.height.add (Count.const _ 4)

theorem space : Uxn.ZK.Proof.Domain.Space u (F c h)
    (fun i => Constraint.subspace (c i) 0 (h i+1)) :=
  Uxn.ZK.Proof.Domain.subspace d.capacity (Count.const u 0) d.height.succ

theorem outside : Value u (F c h) (fun i => Constraint.outside (c i) 0 (h i+1)) :=
  Uxn.ZK.Proof.Domain.outside d.capacity (Count.const u 0) d.height.succ

theorem offset (t : Additive.Label) :
    Value u (F c h) (fun i => Additive.label (c i) 0 (h i+1) t) :=
  Batch.offset d.capacity (Count.const u 0) d.height.succ t

theorem privateRows : Fits e.toClock (fun i => 2^h i) :=
  d.rows.mono fun _ => Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)

end Grid

namespace Shape
variable (p : Shape e u n c h k l s)
include p

theorem pull {f : J → I} (link : Link e a f) (sub : Params a z) (access : Compute.Access u z f) :
    Shape a z (n ∘ f) (c ∘ f) (h ∘ f) (k ∘ f) (l ∘ f) (s ∘ f) :=
  ⟨p.toGrid.pull link sub access,p.security.pull access,p.base.pull access,
    p.aux.pull access,p.shifts.pull access⟩

theorem banks : Count u (fun i => k i+l i+s i+2) :=
  ((p.base.add p.aux).add p.shifts).add (Count.const u 2)

theorem saltWidth : Count u (fun i => 3*n i) := (Count.const _ 3).mul p.security

theorem mix : Count u (fun i => mixExtra (n i) (c i) (h i) (k i+l i) (s i)) :=
  (p.ready.width.mul ((p.base.add p.aux).add (p.shifts.mul (Count.const _ 2)))).sub p.saltWidth

theorem challenge : Count u (fun i => Privacy.mixBits (n i) (c i) (h i) (k i+l i) (s i)) :=
  p.security.add (((Count.const _ 2).mul p.security).add p.mix)

end Shape
end Uxn.ZK.Proof.Universal.Producer

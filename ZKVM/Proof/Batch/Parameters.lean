import ZKVM.Proof.Stream.Loop
import ZKVM.Proof.Terminal.Choice
import Mathlib.Data.List.OfFn

/-! Small parameters may be retained for use throughout a pass. -/
namespace Uxn.ZK.Proof.Stream
open Compiler Compute
variable {I J : Type} {e : Source I} {d : Source J} {u : Env I} {a : J → I}

structure Params (e : Source I) (u : Env I) : Prop where
  data : Produces e u.data
  scale : Poly e.scale u.scale

namespace Params

theorem pull (p : Params e u) (l : Link e d a) : Params d (u.map a) :=
  ⟨p.data.pull l,p.scale.comp a l.scale⟩

theorem get (p : Params e u) {x : I → Bits} (h : Computes u x) : Produces e x :=
  p.data.compute p.scale h

theorem size (p : Params e u) {x : I → Nat} (h : Poly u.scale x) : Poly e.scale x :=
  h.comp id p.scale

theorem counter (p : Params e u) {x : I → Nat} (h : Count u x) : Counter e x :=
  ⟨p.size h.bound,p.get h⟩

theorem empty (e : Source I) : Params e (Env.mk e.scale (fun _ => []) (Poly.const 0)) :=
  ⟨Produces.const _ _,Poly.base⟩

theorem extend (p : Params e u) {x : I → Bits}
    (h : Produces e x) (b : Poly e.scale (fun i => (x i).length)) :
    ∃ v, Params e v ∧ Access u v id ∧ Computes v x := by
  have size : Poly e.scale (fun i => (pair (u.data i) (x i)).length) := by
    simp only [pair_length]
    exact (((Poly.const 2).mul (p.size u.small)).add (Poly.const 1)).add b
  let v : Env I := ⟨_,_,size⟩
  have both : Computes v (fun i => pair (u.data i) (x i)) := Computes.data v
  exact ⟨v,⟨p.data.pair h,Poly.base⟩,⟨both.first,p.scale⟩,both.second⟩

end Params

theorem Counter.params {n : I → Nat} (k : Counter e n) :
    ∃ u, Params e u ∧ Count u n := by
  have size : Poly e.scale (fun i => (unary (n i)).length) := by simpa using k.poly
  let u : Env I := ⟨_,_,size⟩
  exact ⟨u,⟨k.read,Poly.base⟩,Computes.data u⟩

theorem framed {x : I → Bits} (h : Computes u x) : Computes u (fun i => frame (x i)) :=
  (h.pair (Computes.const _ [])).congr fun _ => by simp [pair]

end Uxn.ZK.Proof.Stream

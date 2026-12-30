import ZKVM.Proof.Stack.Growth
import ZKVM.Proof.Compute.Bound

/-!
A uniform procedure computes a family of strings within a single
polynomial time bound. Its finite control is fixed before the input
index is supplied. Composition preserves arbitrary stack suffixes.
-/
namespace Uxn.ZK.Proof.Compute
open Compiler

variable {I J : Type}

def Computes (e : Env I) (x : I → Bits) : Prop :=
  ∃ p : Routine Unit, ∃ t, Poly e.scale t ∧
    ∀ i, p.Carries (frame (e.data i)) (t i) (frame (x i))

namespace Computes
variable {e : Env I} {x y z : I → Bits}

theorem small (h : Computes e x) : Poly e.scale (fun i => (x i).length) := by
  obtain ⟨_,_,cost,act⟩ := h
  refine (e.small.add cost).mono ?_
  intro i
  have le := (act i).growth
  rw [frame_length,frame_length] at le
  omega

theorem data (e : Env I) : Computes e e.data :=
  ⟨Routine.give (),_,Poly.const 1,fun _ _ _ _ => Routine.given _ _⟩

theorem const (e : Env I) (b : Bits) : Computes e (fun _ => b) :=
  ⟨Routine.constant b,_,(((Poly.const 3).mul e.small).add (Poly.const 3)).add
    (Poly.const (2*b.length+2)),fun _ => Routine.constant_cost _ _⟩

theorem congr (h : Computes e x) (eq : ∀ i, x i = y i) : Computes e y :=
  (funext eq : x = y) ▸ h

theorem map (h : Computes e x) (a : J → I) : Computes (e.map a) (fun j => x (a j)) := by
  obtain ⟨p,t,cost,act⟩ := h
  exact ⟨p,_,cost.map a,fun j => act (a j)⟩

theorem comp {d : Env J} (h : Computes e x) (a : J → I)
    (input : Computes d (fun j => e.data (a j)))
    (scale : Poly d.scale (fun j => e.scale (a j))) : Computes d (fun j => x (a j)) := by
  obtain ⟨p,t,u,hp⟩ := input
  obtain ⟨q,l,v,hq⟩ := h
  exact ⟨p.seq q,_,u.add (v.comp a scale),fun j => (hp j).seq (hq (a j))⟩

theorem thenDo (h : Computes e x) (k : Computes ⟨e.scale,x,h.small⟩ y) : Computes e y :=
  k.comp id h Poly.base

theorem apply {t : I → Nat} (h : Computes e x) (p : Routine Unit) (cost : Poly e.scale t)
    (act : ∀ i, p.Carries (frame (x i)) (t i) (frame (y i))) : Computes e y :=
  h.thenDo ⟨p,t,cost,act⟩

theorem pair (a : Computes e x) (b : Computes e y) :
    Computes e (fun i => Compiler.pair (x i) (y i)) := by
  have input := e.small
  have left := a.small
  obtain ⟨p,t,u,hp⟩ := a
  obtain ⟨q,l,v,hq⟩ := b
  refine ⟨p.product q,_,?_,fun i => (hp i).product (hq i)⟩
  with_reducible
    repeat' first | assumption | apply Poly.const | apply Poly.add | apply Poly.mul

private theorem left_size (a : Computes e (fun i => Compiler.pair (x i) (y i))) :
    Poly e.scale (fun i => (x i).length) := a.small.mono (by intros; simp only [pair_length]; omega)

theorem first (a : Computes e (fun i => Compiler.pair (x i) (y i))) : Computes e x := by
  have l := left_size a
  have r : Poly e.scale (fun i => (y i).length) :=
    a.small.mono (by intros; simp only [pair_length]; omega)
  refine a.apply Routine.first ?_ (fun _ => Routine.first_cost _ _)
  with_reducible
    repeat' first | assumption | apply Poly.const | apply Poly.add | apply Poly.mul

theorem second (a : Computes e (fun i => Compiler.pair (x i) (y i))) : Computes e y := by
  have l := left_size a
  refine a.apply Routine.second ?_ (fun _ => Routine.second_cost _ _)
  with_reducible
    repeat' first | assumption | apply Poly.const | apply Poly.add | apply Poly.mul

end Computes
end Uxn.ZK.Proof.Compute

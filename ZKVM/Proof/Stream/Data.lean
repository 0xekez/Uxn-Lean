import ZKVM.Proof.Stream.Clock

/-! Composition of deterministic passes, preserving all stack suffixes. -/
namespace Uxn.ZK.Proof.Stream
open Compiler Compute
variable {I J : Type}

def Produces (e : Source I) (x : I → Bits) : Prop :=
  ∃ p : Routine Unit, ∃ t, Fits e.toClock t ∧
    ∀ i, p.Carries (frame (e.data i)) (t i) (frame (x i))

namespace Produces
variable {e : Source I} {d : Source J} {x y : I → Bits}

theorem fits (h : Produces e x) : Fits e.toClock (fun i => (x i).length) := by
  obtain ⟨_,_,cost,act⟩ := h
  refine (e.fits.add cost).mono ?_
  intro i
  have le := (act i).growth
  rw [frame_length,frame_length] at le
  omega

theorem data (e : Source I) : Produces e e.data :=
  ⟨Routine.give (),_,Fits.const 1,fun _ _ _ _ => Routine.given _ _⟩

theorem const (e : Source I) (b : Bits) : Produces e (fun _ => b) :=
  ⟨Routine.constant b,_,((Fits.left (Poly.const 3) e.fits).add (Fits.const 3)).add
    (Fits.const (2*b.length+2)),fun _ => Routine.constant_cost _ _⟩

theorem congr (h : Produces e x) (eq : ∀ i, x i = y i) : Produces e y :=
  (funext eq : x = y) ▸ h

theorem map (h : Produces e x) (a : J → I) : Produces (e.map a) (fun j => x (a j)) := by
  obtain ⟨p,t,cost,act⟩ := h
  exact ⟨p,_,cost.map a,fun j => act (a j)⟩

theorem on (h : Produces e x) (p : I → Prop) : Produces (e.on p) (fun i => x i.val) := h.map _

theorem comp (h : Produces e x) (a : J → I)
    (input : Produces d (fun j => e.data (a j)))
    (scale : Poly d.scale (fun j => e.scale (a j)))
    (span : Fits d.toClock (fun j => e.span (a j))) : Produces d (fun j => x (a j)) := by
  obtain ⟨p,t,u,hp⟩ := input
  obtain ⟨q,l,v,hq⟩ := h
  exact ⟨p.seq q,_,u.add (v.comp a scale span),fun j => (hp j).seq (hq (a j))⟩

theorem apply {t : I → Nat} (h : Produces e x) (p : Routine Unit) (cost : Fits e.toClock t)
    (act : ∀ i, p.Carries (frame (x i)) (t i) (frame (y i))) : Produces e y := by
  obtain ⟨q,s,c,hq⟩ := h
  exact ⟨q.seq p,_,c.add cost,fun i => (hq i).seq (act i)⟩

theorem compute {a : Env I} (h : Produces e a.data)
    (scale : Poly e.scale a.scale) (v : Computes a x) : Produces e x := by
  obtain ⟨p,t,c,act⟩ := v
  exact h.apply p (.small (c.comp id scale)) act

theorem localize (h : Produces e x) (s : Poly e.scale (fun i => (x i).length))
    (v : Computes ⟨e.scale,x,s⟩ y) : Produces e y := h.compute Poly.base v

theorem pair (a : Produces e x) (b : Produces e y) :
    Produces e (fun i => Compiler.pair (x i) (y i)) := by
  have input := e.fits
  have left := a.fits
  obtain ⟨p,t,u,hp⟩ := a
  obtain ⟨q,l,v,hq⟩ := b
  refine ⟨p.product q,_,?_,fun i => (hp i).product (hq i)⟩
  with_reducible
    repeat' first | assumption | apply Fits.const | apply Fits.add | apply Fits.left (Poly.const _)

private theorem left_size (a : Produces e (fun i => Compiler.pair (x i) (y i))) :
    Fits e.toClock (fun i => (x i).length) :=
  a.fits.mono (by intros; simp only [pair_length]; omega)

theorem first (a : Produces e (fun i => Compiler.pair (x i) (y i))) : Produces e x := by
  have l := left_size a
  have r : Fits e.toClock (fun i => (y i).length) :=
    a.fits.mono (by intros; simp only [pair_length]; omega)
  refine a.apply Routine.first ?_ (fun _ => Routine.first_cost _ _)
  with_reducible
    repeat' first | assumption | apply Fits.const | apply Fits.add | apply Fits.left (Poly.const _)

theorem second (a : Produces e (fun i => Compiler.pair (x i) (y i))) : Produces e y := by
  have l := left_size a
  refine a.apply Routine.second ?_ (fun _ => Routine.second_cost _ _)
  with_reducible
    repeat' first | assumption | apply Fits.const | apply Fits.add | apply Fits.left (Poly.const _)

end Produces
end Uxn.ZK.Proof.Stream

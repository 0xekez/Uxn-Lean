import ZKVM.Proof.Stream.Pass

/-! Subprogram inputs and data-dependent control flow for entire passes. -/
namespace Uxn.ZK.Proof.Stream
open Compiler Compute
open private control control_cost from ZKVM.Proof.Compute.Branch

variable {I J K : Type} {e : Source I} {d : Source J} {c : Source K}
  {f : J → I} {g : K → J} {x : I → Bits} {b : I → Bool}

structure Link (e : Source I) (d : Source J) (a : J → I) : Prop where
  read : Produces d (fun j => e.data (a j))
  scale : Poly d.scale (fun j => e.scale (a j))
  span : Fits d.toClock (fun j => e.span (a j))

theorem Produces.pull (h : Produces e x) (a : Link e d f) :
    Produces d (fun j => x (f j)) := h.comp f a.read a.scale a.span

theorem Link.id (e : Source I) : Link e e (fun i => i) := ⟨Produces.data _,Poly.base,.span _⟩

theorem Link.map (e : Source I) (f : J → I) : Link e (e.map f) f :=
  ⟨Produces.data _,Poly.base,.span _⟩

theorem Link.trans (a : Link e d f) (z : Link d c g) : Link e c (fun k => f (g k)) :=
  ⟨a.read.pull z,a.scale.comp g z.scale,a.span.comp g z.scale z.span⟩

theorem Link.on (a : Link e d f) (p : J → Prop) :
    Link e (d.on p) (fun j => f j.val) := a.trans (.map _ _)

abbrev Flag (e : Source I) (b : I → Bool) := Produces e (fun i => [b i])

theorem Flag.cases (test : Flag e b)
    (yes : Produces (e.on (fun i => b i = true)) (fun i => x i.val))
    (no : Produces (e.on (fun i => b i = false)) (fun i => x i.val)) :
    Produces e x := by
  obtain ⟨check,t,clock,flag⟩ := test
  obtain ⟨p,u,left,ok⟩ := yes
  obtain ⟨q,v,right,other⟩ := no
  let cost (i : I) := if h : b i = true then u ⟨i,h⟩ else v ⟨i,Bool.eq_false_iff.mpr h⟩
  have fits : Fits e.toClock cost := by
    obtain ⟨l,hl⟩ := left.degree
    obtain ⟨r,hr⟩ := right.degree
    refine ((Fits.span e.toClock).mul ((Poly.power l).add (Poly.power r))).mono ?_
    intro i
    rw [Nat.mul_add]
    unfold cost
    split
    · next h => exact (hl ⟨i,h⟩).trans (Nat.le_add_right ..)
    · next h => exact (hr ⟨i,Bool.eq_false_iff.mpr h⟩).trans (Nat.le_add_left ..)
  have work (i : I) : (if b i then p else q).Carries
      (frame (e.data i)) (cost i) (frame (x i)) := by
    unfold cost
    by_cases h : b i = true
    · rw [if_pos h,dif_pos h]
      exact ok ⟨i,h⟩
    · rw [if_neg h,dif_neg h]
      exact other ⟨i,Bool.eq_false_iff.mpr h⟩
  refine ⟨control check p q,_,?_,fun i => control_cost (flag i) (work i)⟩
  have input := e.fits
  with_reducible
    repeat' first | assumption | apply Fits.const | apply Fits.add | apply Fits.left (Poly.const _)

end Uxn.ZK.Proof.Stream

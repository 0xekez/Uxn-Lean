import ZKVM.Proof.Stream.Branch

/-! Iterate a polynomial number of passes over a large state. -/
namespace Uxn.ZK.Proof.Stream
open Compiler Compute
open private iterate from ZKVM.Proof.Compute.Loop

variable {I : Type} {e : Source I} {n : I → Nat} {state : I → Nat → Bits} {out : I → Bits}

def Bounded (c : Clock I) (n : I → Nat) (state : I → Nat → Bits) :=
  ∃ t, Fits c t ∧ ∀ i j, j ≤ n i → (state i j).length ≤ t i

def stage (e : Source I) (h : Bounded e.toClock n state) : Source (Round n) where
  toClock := e.toClock.map Round.index
  data a := state a.index a.pos
  fits := by
    obtain ⟨_,c,b⟩ := h
    exact (c.map Round.index).mono fun j => b _ _ j.le

theorem loop (count : Poly e.scale n) (start : Produces e (fun i => state i 0))
    (size : Bounded e.toClock n state)
    (step : Produces (stage e size)
      (fun a => transition (state a.index) (out a.index) (n a.index) a.pos)) :
    Produces e out := by
  obtain ⟨p,t,cost,ok⟩ := step
  obtain ⟨d,clock⟩ := cost.degree
  have enough (i : I) : ∃ u ≤ (n i+1)*(e.span i*(e.scale i+2)^d+2),
      p.repeatUntil.Carries (frame (state i 0)) u (frame (out i)) :=
    iterate p (state i) (out i) (n i) _ fun j le =>
      ⟨_,clock ⟨i,j,le⟩,ok ⟨i,j,le⟩⟩
  choose u hu work using enough
  exact start.apply p.repeatUntil
    ((Fits.left (count.add (Poly.const 1))
      (((Fits.span e.toClock).mul (Poly.power d)).add (Fits.const 2))).mono hu) work

structure Counter (e : Source I) (n : I → Nat) : Prop where
  poly : Poly e.scale n
  read : Produces e (fun i => unary (n i))

namespace Counter
variable {J : Type} {d : Source J} {a : J → I}

theorem pull (h : Counter e n) (l : Link e d a) : Counter d (fun j => n (a j)) :=
  ⟨h.poly.comp a l.scale,h.read.pull l⟩

theorem on (h : Counter e n) (p : I → Prop) : Counter (e.on p) (fun i => n i.val) :=
  h.pull (Link.map _ _)

theorem succ (h : Counter e n) : Counter e (fun i => n i+1) :=
  ⟨h.poly.add (Poly.const 1),(h.read.cons true).congr fun _ => (unary_succ _).symm⟩

theorem lt {m : I → Nat} (h : Counter e n) (k : Counter e m) :
    Flag e (fun i => decide (n i < m i)) := by
  have size : Poly e.scale (fun i => (pair (unary (n i)) (unary (m i))).length) := by
    simp only [pair_length,unary_length]
    exact (((Poly.const 2).mul h.poly).add (Poly.const 1)).add k.poly
  let env : Env I := ⟨_,_,size⟩
  have data : Computes env (fun i => pair (unary (n i)) (unary (m i))) := Computes.data env
  exact (h.read.pair k.read).localize size (Count.lt data.first data.second)

end Counter

theorem Counter.iterate (num : Counter e n) (state : I → Nat → Bits)
    (start : Produces e (fun i => state i 0)) (size : Bounded e.toClock n state)
    (step : ∀ {J : Type} {d : Source J} (f : J → I) (t : J → Nat), Link e d f →
      Counter d t → (∀ j, t j < n (f j)) → Produces d (fun j => state (f j) (t j)) →
      Produces d (fun j => state (f j) (t j+1))) :
    Produces e (fun i => state i (n i)) := by
  let work := fun i t => pair (e.data i) (pair (unary t) (state i t))
  have fits : Bounded e.toClock n work := by
    obtain ⟨l,p,b⟩ := size
    let head := fun {v} (q : Fits e.toClock v) => (Fits.left (Poly.const 2) q).add (Fits.const 1)
    refine ⟨_,(head e.fits).add ((head (Fits.small num.poly)).add p),?_⟩
    intro i j le
    have hi := b i j le
    simp only [work,pair_length,unary_length]
    omega
  let d := stage e fits
  have input : Produces d (fun u => pair (e.data u.index) (pair (unary u.pos)
      (state u.index u.pos))) := Produces.data d
  have link : Link e d Round.index := ⟨input.first,Poly.base,Fits.span _⟩
  have index : Counter d Round.pos :=
    ⟨(num.poly.map Round.index).mono (fun u => u.le),input.second.first⟩
  have st := input.second.second
  refine loop num.poly ((Produces.data e).pair ((Produces.const e (unary 0)).pair start)) fits ?_
  apply (index.lt (num.pull link)).cases
  · have body := step _ _ (link.on (fun u => decide (u.pos < n u.index) = true)) (index.on _) (fun j => of_decide_eq_true j.property)
      (st.on _)
    refine (((link.read.on _).pair (index.succ.read.on _ |>.pair body)).cons true).congr ?_
    intro j
    rw [transition,if_pos (of_decide_eq_true j.property)]
  · refine ((st.on _).cons false).congr fun j => ?_
    have eq := Nat.le_antisymm j.val.le (Nat.le_of_not_lt (of_decide_eq_false j.property))
    simp only [transition,eq,lt_self_iff_false,if_false]

end Uxn.ZK.Proof.Stream

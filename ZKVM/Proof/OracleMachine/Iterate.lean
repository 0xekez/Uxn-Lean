import ZKVM.Proof.OracleMachine.Loop

/-! Counted oracle calls with access to the original input on every round. -/
namespace Uxn.ZK.Proof.Stream
open Compiler Compute
variable {I : Type} {e : Source I} {mode : Cost.Access} {n : I → Nat}

theorem Calls.iterate (num : Counter e n) (state : I → Nat → Bits) (g : I → Nat → Oracle)
    (start : Produces e (fun i => state i 0)) (size : Bounded e.toClock n state)
    (step : ∀ {J : Type} {d : Source J} (f : J → I) (t : J → Nat), Link e d f →
      Counter d t → (∀ j, t j < n (f j)) → Produces d (fun j => state (f j) (t j)) →
      Calls d mode (fun j => g (f j) (t j)) (fun j => state (f j) (t j+1))
        (fun j => g (f j) (t j+1))) :
    Calls e mode (fun i => g i 0) (fun i => state i (n i)) (fun i => g i (n i)) := by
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
  refine loop (g := g) num.poly
    ((Produces.data e).pair ((Produces.const e (unary 0)).pair start)) fits ?_
  apply Calls.cases (index.lt (num.pull link))
  · let p := fun u : Round n => decide (u.pos < n u.index) = true
    have lt (j : Subtype p) := of_decide_eq_true j.property
    have body := step _ _ (link.on p) (index.on p) lt (st.on p)
    have next := body.map (y := fun j => true :: work j.val.index (j.val.pos+1))
      fun _ l data => (((link.read.on p).pull l).pair
        (((index.succ.read.on p).pull l).pair data)).cons true
    refine next.congr (fun j => ?_) (fun j => ?_)
    · rw [transition,if_pos (lt j)]
    · rw [min_eq_left (lt j)]
  · refine (Calls.pure ((st.on _).cons false) mode _).congr (fun j => ?_) (fun j => ?_)
    · have eq := Nat.le_antisymm j.val.le (Nat.le_of_not_lt (of_decide_eq_false j.property))
      simp only [transition,eq,lt_self_iff_false,if_false]
    · have eq := Nat.le_antisymm j.val.le (Nat.le_of_not_lt (of_decide_eq_false j.property))
      rw [eq,min_eq_right (Nat.le_succ _)]

end Uxn.ZK.Proof.Stream

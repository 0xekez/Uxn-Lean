import ZKVM.Proof.Universal.Cpu.Air

/-! A prefix scan checks one residual per bit. The initial value and
each predecessor are available as linear expressions. -/
namespace Uxn.ZK.Proof.Universal.Cpu.Air
open Polynomial
variable {R : Type} {n : Nat}

theorem degree_add [CommRing R] {d : Nat} {x y : R[X]}
    (hx : x.natDegree ≤ d) (hy : y.natDegree ≤ d) : (x+y).natDegree ≤ d :=
  (natDegree_add_le x y).trans (max_le hx hy)

namespace Scan

def before (initial : R) (w : Lane R n) (i : Fin n) :=
  if _ : i.val = 0 then initial else w ⟨i.val-1,by omega⟩

def residuals [CommRing R] (initial : R) (step : Fin n → R → R) (w : Lane R n) : List R :=
  List.ofFn fun i => w i - step i (before initial w i)

theorem correct [CommRing R] {initial : R} {step : Fin n → R → R}
    {honest : Lane R n} (h : ∀ i, honest i = step i (before initial honest i))
    (w : Lane R n) : Vanish (residuals initial step w) ↔ w = honest := by
  rw [residuals,vanish_ofFn]
  simp only [sub_eq_zero]
  constructor
  · intro hw
    funext i
    cases n with
    | zero => exact Fin.elim0 i
    | succ n =>
      induction i using Fin.induction with
      | zero => rw [hw,h]; rfl
      | succ i ih =>
        rw [hw,h]
        exact congrArg _ ih
  · rintro rfl
    exact h

theorem before_degree [CommRing R] {d : Nat} {initial : R[X]} {w : Lane R[X] n}
    (h : initial.natDegree ≤ d) (hw : Bounded d w) (i : Fin n) :
    (before initial w i).natDegree ≤ d := by
  unfold before
  split
  · exact h
  · exact hw _

theorem degree [CommRing R] {d : Nat} {initial : R[X]} {step : Fin n → R[X] → R[X]}
    {w : Lane R[X] n} (h : initial.natDegree ≤ d) (hw : Bounded d w)
    (hs : ∀ i c, c.natDegree ≤ d → (step i c).natDegree ≤ d+d) :
    Quadratic d (residuals initial step w) := by
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact degree_sub ((hw i).trans (Nat.le_add_right d d)) (hs i _ (before_degree h hw i))

theorem before_map {S : Type} (g : R → S) (initial : R) (w : Lane R n) (i : Fin n) :
    g (before initial w i) = before (g initial) (g ∘ w) i := by
  unfold before
  split <;> rfl

theorem eval_residuals [CommRing R] (t : R) {step : Fin n → R[X] → R[X]} {next : Fin n → R → R}
    (hs : ∀ i x, eval t (step i x) = next i (eval t x)) (initial : R[X]) (w : Lane R[X] n) :
    (residuals initial step w).map (eval t) =
      residuals (eval t initial) next (eval t ∘ w) := by
  simp only [residuals,List.map_ofFn,Function.comp_def,eval_sub,hs,before_map]

end Scan
end Uxn.ZK.Proof.Universal.Cpu.Air

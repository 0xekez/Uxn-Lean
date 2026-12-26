import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

/-!
Unnormalized Hamming distance, also for words of pairs. All
cardinalities in the proximity argument count evaluation points.
No probability measure or field characteristic is assumed here.
-/
namespace Uxn.ZK.Proof.Proximity
open Finset
open scoped Classical
noncomputable section
variable {I A K : Type} [Fintype I]

def misses (x y : I → A) := univ.filter (fun i => x i ≠ y i)

def distance (x y : I → A) := (misses x y).card

@[simp] theorem mem_misses {x y : I → A} {i : I} :
    i ∈ misses x y ↔ x i ≠ y i := by simp [misses]

theorem distance_symm (x y : I → A) : distance x y = distance y x := by
  have h : misses x y = misses y x := by ext; simp [ne_comm]
  rw [distance,h,distance]

theorem triangle (x y z : I → A) :
    distance x z ≤ distance x y + distance y z := by
  apply le_trans _ (card_union_le (misses x y) (misses y z))
  apply card_le_card
  intro i hi
  simp only [mem_misses,mem_union] at hi ⊢
  exact or_iff_not_imp_left.mpr (fun h eq => hi ((not_not.mp h).trans eq))

abbrev Space (I K : Type) [Field K] := Submodule K (I → K)
variable [Field K]

def Near (C : Space I K) (r : Nat) (x : I → K) :=
  ∃ v ∈ C, distance x v ≤ r

def Separated (C : Space I K) (r : Nat) :=
  ∀ ⦃v w⦄, v ∈ C → w ∈ C → distance v w ≤ r → v = w

omit [Fintype I]

def line (x y : I → K) (z : K) := x + z • y

def pair (x y : I → K) (i : I) := (x i,y i)

theorem line_at (x y : I → K) (z : K) (i : I) :
    line x y z i = x i + z * y i := rfl

theorem line_mem {C : Space I K} {x y : I → K} (hx : x ∈ C) (hy : y ∈ C) (z : K) :
    line x y z ∈ C := C.add_mem hx (C.smul_mem _ hy)

theorem lines_meet {x y u v : I → K} {a b : K} {i : I}
    (ne : a ≠ b) (ha : line x y a i = line u v a i) (hb : line x y b i = line u v b i) :
    pair x y i = pair u v i := by
  simp only [line_at] at ha hb
  have eq : (a-b)*(y i-v i) = 0 := by
    calc
      _ = (x i+a*y i)-(u i+a*v i)-((x i+b*y i)-(u i+b*v i)) := by ring
      _ = _ := by rw [ha,hb,sub_self,sub_self,sub_self]
  have snd := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr ne))
  rw [snd] at ha
  exact Prod.ext (add_right_cancel ha) snd

end
end Uxn.ZK.Proof.Proximity

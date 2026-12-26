import ZKVM.Proof.Domain.Space
import ZKVM.Proof.Constraint.Subcube

/-!
Repeated projections implement every FRI domain, including the
terminal one. Appending a point to a basis also implements the
vanishing polynomial by projecting down to dimension zero.
-/
namespace Uxn.ZK.Proof.Domain
open Proximity Compute Arithmetic
open private shrink from ZKVM.Proof.Proximity.Domain

section
variable {f : Binary} {b h m n : Nat}

private theorem shrink_axes (eq : n = m+1) (s : Cube f n) :
    axes (shrink eq s) = cut f (axes s) := by
  subst n
  exact axes_drop s

theorem axes_level (s : Cube f (h+(b+3))) (j : Nat) (le : j ≤ h) :
    axes (s.atLevel j le) = (cut f)^[h-j] (axes s) := by
  rw [Cube.atLevel]
  split
  · next eq => subst j; simp
  · next diff =>
    rw [shrink_axes,axes_level s (j+1) (by omega),
      show h-j = h-(j+1)+1 by omega,Function.iterate_succ_apply']
termination_by h-j

theorem vanish (s : Cube f m) (x : f.K) :
    (cut f)^[m] (axes s ++ [x]) = [s.vanish x] := by
  induction m generalizing x with
  | zero => simp [axes,Cube.vanish]
  | succ m ih =>
    rw [Function.iterate_succ_apply,Cube.vanish,← ih,axes_drop,axes_cons]
    simp [cut]

end

namespace Space
variable {I : Type} {e : Env I} {f : I → Binary} {b h m n : I → Nat}

theorem level {s : (i : I) → Cube (f i) (h i+(b i+3))}
    (v : Space e f s) (field : Ready e f) (height : Count e h) (j : Count e n)
    (le : ∀ i, n i ≤ h i) : Space e f (fun i => (s i).atLevel (n i) (le i)) := by
  refine Known.eq (Known.many v field (height.sub j) ?_) (fun i => (axes_level _ _ (le i)).symm)
  intro i
  rw [axes_length]
  exact (Nat.sub_le ..).trans (Nat.le_add_right ..)

theorem vanish {s : (i : I) → Cube (f i) (m i)}
    (v : Space e f s) (field : Ready e f) {x : (i : I) → (f i).K}
    (z : Value e f x) : Value e f (fun i => (s i).vanish (x i)) := by
  have both := Known.append v (Known.singleton z)
  have all := both.many field v.dim (by simp)
  exact (all.eq (y := fun i => [(s i).vanish (x i)]) (fun _ => Domain.vanish ..)).only

theorem slice {s : (i : I) → Cube (f i) (m i)}
    (v : Space e f s) (w : Width e f) (count : Count e n) (le : ∀ i, n i ≤ m i) :
    Space e f (fun i => (s i).slice (le i)) := by
  refine Known.ofFn w count (fun i j => ((s i).slice (le i)).point (axis j)) ?_
  intro J d a j access idx
  refine (v.pull access).point (w.pull access) (x := fun u =>
    Cube.extend (m (a u)) (axis (j u))) ?_
  refine Compute.ofFn (v.dim.pull access) _ ?_
  intro K c q k more pos
  refine ((idx.pull more).eq pos).congr fun u => ?_
  simp only [Cube.extend,axis]
  split
  · rfl
  · next bad =>
    have ne : (j (q u)).val ≠ (k u).val := by have := (j (q u)).isLt; omega
    simp [ne]

end Space
end Uxn.ZK.Proof.Domain

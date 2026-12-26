import ZKVM.Proof.Universal.Cpu.Safe

/-! A shape chooses among linear forms. The sum is evaluated at
arbitrary field points, so there is no branching on an opened value. -/
namespace Uxn.ZK.Proof.Universal.Cpu
open Air Polynomial
variable {R : Type} {n d : Nat}

def blend [CommRing R] (weights : Shape → R) (v : Shape → R) : R :=
  ∑ s, weights s * v s

def mix [CommRing R] (weights : Shape → R) (v : Shape → Lane R n) : Lane R n :=
  fun i => blend weights fun s => v s i

theorem blend_single [CommRing R] (s : Shape) (v : Shape → R) :
    blend (Shape.single R s) v = v s := by simp [blend,Shape.single]

theorem mix_single [CommRing R] (s : Shape) (v : Shape → Lane R n) :
    mix (Shape.single R s) v = v s := funext fun _ => blend_single _ _

theorem blend_degree [CommRing R] {w v : Shape → R[X]}
    (hw : ∀ s, (w s).natDegree ≤ d) (hv : ∀ s, (v s).natDegree ≤ d) :
    (blend w v).natDegree ≤ d+d :=
  natDegree_sum_le_of_forall_le _ _ fun i _ =>
    natDegree_mul_le.trans (Nat.add_le_add (hw i) (hv i))

theorem mix_degree [CommRing R] {w : Shape → R[X]} {v : Shape → Lane R[X] n}
    (hw : ∀ s, (w s).natDegree ≤ d) (hv : ∀ s, Bounded d (v s)) :
    Bounded (d+d) (mix w v) := fun i => blend_degree hw (fun s => hv s i)

theorem eval_blend [CommRing R] (t : R) (w v : Shape → R[X]) :
    eval t (blend w v) = blend (eval t ∘ w) (eval t ∘ v) := by
  simp only [blend,eval_finsetSum,eval_mul,Function.comp_apply]

theorem eval_mix [CommRing R] (t : R) (w : Shape → R[X]) (v : Shape → Lane R[X] n) :
    eval t ∘ mix w v = mix (eval t ∘ w) (fun s => eval t ∘ v s) :=
  funext fun _ => eval_blend _ _ _

theorem equal_degree [CommRing R] {x y : Lane R[X] n}
    (hx : Bounded (d+d) x) (hy : Bounded (d+d) y) : Quadratic d (equal x y) := by
  intro p hp
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
  exact degree_sub (hx _) (hy _)

theorem bound_raise [CommRing R] {x : Lane R[X] n} (h : Bounded d x) : Bounded (d+d) x :=
  fun i => (h i).trans (Nat.le_add_right d d)

theorem eval_equal [CommRing R] (t : R) (x y : Lane R[X] n) :
    (equal x y).map (eval t) = equal (eval t ∘ x) (eval t ∘ y) := by
  simp only [equal,List.map_ofFn,Function.comp_def,eval_sub]

end Uxn.ZK.Proof.Universal.Cpu

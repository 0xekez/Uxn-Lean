import ZKVM.Proof.Proximity.Quadratic

/-!
A projection pairs evaluation points in fibres of a monic quadratic.
The FRI fold evaluates the line interpolating each pair at the same
challenge z. It is defined for every field challenge, including a
point of the original evaluation domain.
-/
namespace Uxn.ZK.Proof.Proximity
open Polynomial

structure Projection {I J K : Type} [Field K] (x : I → K) (y : J → K) where
  slots : I ≃ J × Bool
  source : Function.Injective x
  target : Function.Injective y
  quadratic : ∃ q : K[X], q.Monic ∧ q.natDegree = 2 ∧
    ∀ i, q.eval (x i) = y (slots i).1

namespace Projection
variable {I J K : Type} [Field K] {x : I → K} {y : J → K}
    (s : Projection x y)

noncomputable def q := s.quadratic.choose

theorem monic : s.q.Monic := s.quadratic.choose_spec.1

theorem degree : s.q.natDegree = 2 := s.quadratic.choose_spec.2.1

theorem maps (i : I) : s.q.eval (x i) = y (s.slots i).1 := s.quadratic.choose_spec.2.2 i

def slot (j : J) (b : Bool) := s.slots.symm (j,b)

def slope (f : I → K) (j : J) :=
  (f (s.slot j true) - f (s.slot j false)) / (x (s.slot j true) - x (s.slot j false))

def base (f : I → K) (j : J) := f (s.slot j false) - x (s.slot j false)*s.slope f j

def fold (f : I → K) (z : K) (j : J) := s.base f j + z*s.slope f j

/-- Compute a fold from the two openings at a queried fibre. -/
def interpolate (i : J) (a b z : K) :=
  let low := x (s.slot i false)
  a + (z-low)*((b-a)/(x (s.slot i true)-low))

theorem local_fold (i : J) (f : I → K) (z : K) :
    s.interpolate i (f (s.slot i false)) (f (s.slot i true)) z = s.fold f z i := by
  unfold interpolate fold base slope
  ring

def reduce (f : I → K) (z : K) (i : J) : K :=
  s.interpolate i (f (s.slot i false)) (f (s.slot i true)) z

theorem reduce_eq (f : I → K) (z : K) : s.reduce f z = s.fold f z :=
  funext fun i => s.local_fold i f z

def expand (u v : J → K) (i : I) := u (s.slots i).1 + x i * v (s.slots i).1

theorem distinct (j : J) : x (s.slot j true) ≠ x (s.slot j false) :=
  fun eq => Bool.false_ne_true (congrArg Prod.snd (s.slots.symm.injective (s.source eq))).symm

theorem fold_source (f : I → K) (j : J) (b : Bool) :
    s.fold f (x (s.slot j b)) j = f (s.slot j b) := by
  unfold fold base
  cases b with
  | false => exact sub_add_cancel _ _
  | true =>
    have eq : (x (s.slot j true)-x (s.slot j false))*s.slope f j =
        f (s.slot j true)-f (s.slot j false) :=
      mul_div_cancel₀ _ (sub_ne_zero.mpr (s.distinct j))
    rw [sub_mul] at eq
    rw [sub_add_eq_add_sub,add_sub_assoc,eq]
    ring

theorem expand_fold (f : I → K) : s.expand (s.base f) (s.slope f) = f := by
  funext i
  obtain ⟨⟨j,b⟩,rfl⟩ := s.slots.symm.surjective i
  simp only [expand,Equiv.apply_symm_apply]
  exact s.fold_source f j b

theorem identify {f : I → K} {u v : J → K} (eq : f = s.expand u v) :
    s.base f = u ∧ s.slope f = v := by
  have hit (j : J) (b : Bool) : line (s.base f) (s.slope f) (x (s.slot j b)) j =
      line u v (x (s.slot j b)) j := by
    change s.fold f _ j = _
    rw [s.fold_source,eq]
    simp [expand,slot,line_at]
  have same (j : J) := lines_meet (s.distinct j) (hit j true) (hit j false)
  exact ⟨funext fun j => congrArg Prod.fst (same j),funext fun j => congrArg Prod.snd (same j)⟩

theorem polynomial (u v : K[X]) (i : I) :
    (combine s.q u v).eval (x i) =
      s.expand (fun j => u.eval (y j)) (fun j => v.eval (y j)) i := by
  rw [eval_combine,s.maps]
  rfl

theorem expand_mem {u v : J → K} {d : Nat} (hu : u ∈ rs y d) (hv : v ∈ rs y d) :
    s.expand u v ∈ rs x (2*d+1) := by
  obtain ⟨a,da,ea⟩ := hu
  obtain ⟨b,db,eb⟩ := hv
  refine ⟨_,combine_degree s.degree da db,?_⟩
  rw [funext ea,funext eb]
  exact fun i => (s.polynomial _ _ i).symm

theorem complete {f : I → K} {d : Nat} (code : f ∈ rs x (2*d+1)) (z : K) :
    s.fold f z ∈ rs y d := by
  obtain ⟨p,deg,rep⟩ := code
  obtain ⟨u,v,hu,hv,rfl⟩ := decompose s.monic s.degree deg
  have eq := funext fun i => (rep i).trans (s.polynomial u v i)
  obtain ⟨a,b⟩ := s.identify eq
  change line (s.base f) (s.slope f) z ∈ _
  rw [a,b]
  apply line_mem
  · exact ⟨u,hu,fun _ => rfl⟩
  · exact ⟨v,hv,fun _ => rfl⟩

end Projection
end Uxn.ZK.Proof.Proximity

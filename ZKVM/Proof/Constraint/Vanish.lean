import ZKVM.Proof.Constraint.Interpolation

/-!
A logarithmic-size public formula for a vanishing polynomial.
Each binary projection has kernel {0,δ}. Composing projections
annihilates the whole cube. A translation gives the polynomial for
any coset, including a private coset outside the query domain.
-/
namespace Uxn.ZK.Proof.Proximity.Cube
open Constraint Polynomial
variable {f : Binary} {d : Nat}

def vanish : {d : Nat} → Cube f d → f.K → f.K
  | 0, _, t => t
  | _+1, s, t => vanish s.drop (project s.delta t)

theorem point_zero (s : Cube f d) : s.point (fun _ => false) = 0 := by
  let z : VectorBits d := fun _ => false
  have eq := s.add z z
  rw [f.cancel] at eq
  exact eq

theorem vanish_point (s : Cube f d) (x : VectorBits d) : s.vanish (s.point x) = 0 := by
  induction d with
  | zero =>
    rw [Subsingleton.elim x (fun _ => false),vanish,point_zero]
  | succ d ih =>
    obtain ⟨⟨b,y⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (d+1) => Bool)).surjective x
    change s.vanish (s.point (push b y)) = 0
    rw [vanish]
    cases b with
    | false => exact ih s.drop y
    | true =>
      rw [s.other,project_add]
      change s.drop.vanish (_ + s.delta * (s.delta + s.delta)) = _
      rw [f.cancel,mul_zero,add_zero]
      exact ih s.drop y

theorem vanish_only (s : Cube f d) {t : f.K} (root : s.vanish t = 0) :
    ∃ x, t = s.point x := by
  induction d generalizing t with
  | zero => exact ⟨_,root.trans s.point_zero.symm⟩
  | succ d ih =>
    rw [vanish] at root
    obtain ⟨y,eq⟩ := ih s.drop root
    change project s.delta t = project s.delta (s.point (push false y)) at eq
    rcases project_eq eq with same|other
    · exact ⟨_,same⟩
    · exact ⟨_,other.trans (s.other y).symm⟩

theorem vanish_poly (s : Cube f d) :
    ∃ p : f.K[X], p.Monic ∧ p.natDegree = 2^d ∧ ∀ t, s.vanish t = p.eval t := by
  induction d with
  | zero => exact ⟨X,monic_X,by simp,fun _ => eval_X.symm⟩
  | succ d ih =>
    obtain ⟨p,mon,deg,eq⟩ := ih s.drop
    let q : f.K[X] := X*(X+C s.delta)
    have mq : q.Monic := monic_X.mul (monic_X_add_C _)
    have dq : q.natDegree = 2 := by
      unfold q
      rw [monic_X.natDegree_mul (monic_X_add_C _),natDegree_X,natDegree_X_add_C]
    refine ⟨_,mon.comp mq (by omega),?_,?_⟩
    · rw [natDegree_comp,deg,dq,Nat.pow_succ]
    · intro t
      rw [vanish,eq,eval_comp]
      simp [q,project]

theorem coset_poly (s : Cube f d) (c : f.K) :
    ∃ p : f.K[X], p.Monic ∧ p.natDegree = 2^d ∧ ∀ t, s.vanish (t-c) = p.eval t := by
  obtain ⟨p,mon,deg,eq⟩ := s.vanish_poly
  refine ⟨_,mon.comp (monic_X_sub_C c) (by simp),by simp [natDegree_comp,deg],?_⟩
  simp [eval_comp,eq]

end Uxn.ZK.Proof.Proximity.Cube

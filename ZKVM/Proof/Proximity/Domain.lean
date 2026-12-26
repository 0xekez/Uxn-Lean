import ZKVM.Proof.Proximity.Cube
import ZKVM.Proof.Proximity.Schedule

/-!
Instantiating the full sequence of additive domains. The executable
representation uses only bits, field operations and fibre indices.
All polynomials are confined to proofs.
-/
namespace Uxn.ZK.Proof.Proximity.Cube
open Polynomial
variable {f : Binary} {m b h : Nat}

def projection (s : Cube f (m+1)) : Projection s.point s.drop.point where
  slots := (Fin.consEquiv (fun _ : Fin (m+1) => Bool)).symm.trans (Equiv.prodComm _ _)
  source := s.inj
  target := s.drop.inj
  quadratic := by
    refine ⟨X*(X + C s.delta),monic_X.mul (monic_X_add_C _),?_,?_⟩
    · rw [monic_X.natDegree_mul (monic_X_add_C _),natDegree_X,natDegree_X_add_C]
    · intro i
      obtain ⟨⟨b,x⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (m+1) => Bool)).surjective i
      rw [eval_mul,eval_X,eval_add,eval_X,eval_C]
      change project s.delta (s.point (push b x)) = s.drop.point (Fin.tail (push b x))
      have tail : Fin.tail (α := fun _ => Bool) (push b x) = x := Fin.tail_cons (α := fun _ => Bool) b x
      rw [tail]
      cases b with
      | false => rfl
      | true =>
        rw [s.other,project_add]
        change _ + s.delta * (s.delta + s.delta) = _
        rw [f.cancel,mul_zero,add_zero]
        rfl

private def shrink {k : Nat} (eq : k = m+1) (s : Cube f k) : Cube f m :=
  (eq ▸ s : Cube f (m+1)).drop

private def smaller {k : Nat} (eq : k = m+1) (s : Cube f k) :
    Projection s.point (shrink eq s).point := by
  subst k
  exact projection s

def atLevel (top : Cube f (h+(b+3))) (j : Nat) (le : j ≤ h) : Cube f (j+(b+3)) :=
  if same : j = h then same.symm ▸ top
  else shrink (show j+1+(b+3) = j+(b+3)+1 by omega) (atLevel top (j+1) (by omega))
termination_by h-j

end Uxn.ZK.Proof.Proximity.Cube

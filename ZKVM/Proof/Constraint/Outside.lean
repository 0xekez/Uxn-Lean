import ZKVM.Proof.Constraint.Vanish

/-!
Use the spare field bit to obtain a point outside the public query
domain, including after the first projection. Translating any subcube
by this point gives a set of private nodes disjoint from all queries.
-/
namespace Uxn.ZK.Proof.Proximity.Cube
open private shrink from ZKVM.Proof.Proximity.Domain

variable {f : Binary} {l d : Nat}

def extra (le : d < f.width) : f.K :=
  f.encode (fun i => i == ⟨d,le⟩)

theorem extra_out (le : d < f.width) (x : VectorBits d) :
    extra (f := f) le ≠ (initial le.le).point x := by
  intro eq
  have bad := congrFun (f.encode.injective eq) ⟨d,le⟩
  simp [extend] at bad

def lower (eq : l = d+1) (s : Cube f l) (c : f.K) :=
  project (eq ▸ s : Cube f (d+1)).delta c

theorem lower_out (eq : l = d+1) (s : Cube f l) {c : f.K}
    (out : ∀ i, c ≠ s.point i) (x : VectorBits d) :
    lower eq s c ≠ (shrink eq s).point x := by
  subst l
  intro same
  change project s.delta c = project s.delta (s.point (push false x)) at same
  rcases project_eq same with hit|other
  · exact out _ hit
  · exact out _ (other.trans (s.other x).symm)

end Uxn.ZK.Proof.Proximity.Cube

namespace Uxn.ZK.Proof.Constraint
open Proximity Columns

variable (n b h : Nat)

def domain : Cube (field n b (h+1)) (h+(b+3)) :=
  (initial n b (h+1)).atLevel h (Nat.le_succ h)

def outside : Base n b h :=
  Cube.lower (show h+1+(b+3) = h+(b+3)+1 by omega) (initial n b (h+1))
    (Cube.extra (spare n b (h+1)))

theorem outside_domain (i : Position b h) : outside n b h ≠ (domain n b h).point i := by
  rw [domain,Cube.atLevel,dif_neg (Nat.ne_of_lt (Nat.lt_succ_self h)),Cube.atLevel,dif_pos rfl]
  exact Cube.lower_out (show h+1+(b+3) = h+(b+3)+1 by omega) (initial n b (h+1))
    (Cube.extra_out (spare n b (h+1))) i

end Uxn.ZK.Proof.Constraint

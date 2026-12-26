import ZKVM.Proof.Additive.Fibre

/-!
Evaluate the same polynomial on a different coset. Each recursive
call halves the number of rows and the degree bound. There are
exactly two recursive calls per nontrivial table.
-/
namespace Uxn.ZK.Proof.Additive
open Proximity Polynomial

variable {f : Binary} {d : Nat}

def transfer : {d : Nat} → Cube f d → f.K → f.K → Table f.K d → Table f.K d
  | 0, _, _, _, v => v
  | _+1, u, c, t, .pair lo hi =>
    let y := slope u lo hi
    let recenter := transfer u.drop (project u c) (project u t)
    let a := recenter (base u c lo y)
    let b := recenter y
    .pair (expand u t a b false) (expand u t a b true)

theorem break_up (u : Cube f (d+1)) {p : f.K[X]} (small : p.natDegree < 2^(d+1)) :
    ∃ a b : f.K[X], a.natDegree < 2^d ∧ b.natDegree < 2^d ∧ Maps u p a b := by
  let q : f.K[X] := X*(X+C u.delta)
  have monic : q.Monic := monic_X.mul (monic_X_add_C _)
  have deg : q.natDegree = 2 := by
    unfold q
    rw [monic_X.natDegree_mul (monic_X_add_C _),natDegree_X,natDegree_X_add_C]
  have room := Nat.two_pow_pos d
  rw [Nat.pow_succ'] at small
  obtain ⟨a,b,da,db,rfl⟩ := decompose (d := 2^d-1) monic deg (p := p) (by omega)
  refine ⟨a,b,by omega,by omega,fun t => ?_⟩
  rw [eval_combine]
  simp [q,project,Cube.project]

theorem transfer_correct {u : Cube f d} {c : f.K} {v : Table f.K d} {p : f.K[X]}
    (small : p.natDegree < 2^d) (ok : Represents u c v p) (t : f.K) :
    Represents u t (transfer u c t v) p := by
  induction d generalizing c t p with
  | zero =>
    have const := eq_C_of_natDegree_le_zero (show p.natDegree ≤ 0 from Nat.le_of_lt_succ small)
    intro i
    rw [transfer,ok,const,eval_C,eval_C]
  | succ d ih =>
    obtain ⟨lo,hi⟩ := v
    obtain ⟨a,b,da,db,map⟩ := break_up u small
    obtain ⟨low,high⟩ := split map ok
    rw [transfer]
    exact join map (ih da low _) (ih db high _)

end Uxn.ZK.Proof.Additive

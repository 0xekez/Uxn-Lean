import ZKVM.Proof.Universal.Geometry
import ZKVM.Proof.Universal.Coordinate

/-!
An indicator for a specified low-bit prefix of a binary cube.
Reverse the basis so projection first removes the unrestricted high
bits. Each remaining projection contributes one normalized linear
factor in the projected coordinate. The verifier evaluates a chain
of h projections, independently of the size of the selected subcube.
-/
namespace Uxn.ZK.Proof.Universal.Adjacent
open Proximity Polynomial
variable {f : Binary} {h : Nat}

private abbrev Clear (k : Nat) (a : VectorBits h) :=
  ∀ i : Fin h, i.rev.val < k → a i = false

private theorem clear_push (k : Nat) (b : Bool) (a : VectorBits h) :
    Clear k (Cube.push b a) ↔ (h < k → b = false) ∧ Clear k a := by
  constructor
  · intro ok
    exact ⟨by simpa [Cube.push] using ok 0,
      fun i => by simpa [Cube.push] using ok i.succ⟩
  · rintro ⟨front,tail⟩ i
    cases i using Fin.cases with
    | zero => simpa [Cube.push] using front
    | succ i => simpa [Cube.push] using tail i

private theorem push_false (h : Nat) :
    Cube.push false (fun _ : Fin h => false) = (fun _ => false) := by
  funext i
  cases i using Fin.cases <;> simp [Cube.push]

private def project : {h : Nat} → Cube f h → Nat → f.K → f.K
  | 0, _, _, _ => 1
  | h+1, s, k, x =>
    (if h < k then 1 - x / s.delta else 1) * project s.drop k (Cube.project s.delta x)

private theorem project_point (s : Cube f h) (k : Nat) (a : VectorBits h) :
    project s k (s.point a) = if Clear k a then 1 else 0 := by
  induction h with
  | zero => simp [project,Clear]
  | succ h ih =>
    obtain ⟨⟨b,y⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (h+1) => Bool)).surjective a
    change project s k (s.point (Cube.push b y)) = if Clear k (Cube.push b y) then 1 else 0
    have next : Cube.project s.delta (s.point (Cube.push b y)) = s.drop.point y := by
      cases b with
      | false => rfl
      | true =>
        rw [s.other,Cube.project_add]
        change _ + s.delta * (s.delta+s.delta) = _
        rw [f.cancel,mul_zero,add_zero]
        rfl
    rw [project,next,ih]
    simp only [clear_push]
    by_cases keep : h < k
    · by_cases yes : Clear k y
      · have zero : y = fun _ => false := funext fun i => yes i (i.rev.isLt.trans keep)
        rw [if_pos yes,if_pos keep,mul_one]
        simp only [keep,true_implies]
        cases b <;> simp [zero,Cube.delta,push_false,Cube.point_zero,
          show s.point (Cube.push true (fun _ => false)) ≠ 0 from Uxn.ZK.Proof.Additive.delta_ne s]
      · simp [yes]
    · simp [keep]

private theorem project_poly (s : Cube f h) (k : Nat) :
    ∃ p : f.K[X], p.natDegree < 2^h ∧ ∀ t, project s k t = p.eval t := by
  induction h with
  | zero => exact ⟨1,by simp,by simp [project]⟩
  | succ h ih =>
    obtain ⟨p,degree,ev⟩ := ih s.drop
    let q : f.K[X] := X*(X+C s.delta)
    let a : f.K[X] := if h < k then 1-X*C (s.delta⁻¹) else 1
    have dq : q.natDegree = 2 := by
      unfold q
      rw [monic_X.natDegree_mul (monic_X_add_C _),natDegree_X,natDegree_X_add_C]
    have da : a.natDegree ≤ 1 := by
      unfold a
      split
      · exact (natDegree_sub_le ..).trans (max_le (by simp)
          ((natDegree_mul_C_le ..).trans (by simp)))
      · simp
    refine ⟨a * p.comp q,lt_of_le_of_lt natDegree_mul_le ?_,?_⟩
    · rw [natDegree_comp,dq,Nat.pow_succ]; omega
    · intro t
      rw [project,ev,eval_mul,eval_comp]
      simp [a,q,apply_ite (eval t),Cube.project,div_eq_mul_inv]
      rw [mul_comm t (s.delta⁻¹)]

private def reversed (s : Cube f h) : Cube f h where
  point a := s.point (a ∘ Fin.rev)
  inj := by
    intro a b eq
    funext i
    simpa using congrFun (s.inj eq) i.rev
  add x y := s.add (x ∘ Fin.rev) (y ∘ Fin.rev)

/-- The public projection constants are independent of the evaluation
point. Retain the inverse only for levels used in a normalized factor. -/
inductive PrefixPlan (K : Type) where
  | done
  | layer (level : Nat) (delta inv : K) (rest : PrefixPlan K)

namespace PrefixPlan

private def dropWith (s : Cube f (h+1)) (d : f.K) (eq : d = s.delta) : Cube f h where
  point y := Cube.project d (s.point (Cube.push false y))
  inj := by subst d; exact s.drop.inj
  add := by subst d; exact s.drop.add

private theorem drop_eq (s : Cube f (h+1)) : dropWith s s.delta rfl = s.drop := rfl

private def compile (limit : Nat) : {h : Nat} → Cube f h → PrefixPlan f.K
  | 0, _ => .done
  | h+1, s =>
    let d := s.delta
    .layer h d (if h < limit then d⁻¹ else 0) (compile limit (dropWith s d rfl))

def prepare (s : Cube f h) (limit : Nat) := compile limit (reversed s)

def run {K : Type} [Field K] (k : Nat) : PrefixPlan K → K → K
  | .done, _ => 1
  | .layer level d inv rest, x =>
    let y := run k rest (x*(x+d))
    if level < k then (1-x*inv)*y else y

private theorem compile_run (s : Cube f h) (limit k : Nat) (le : k ≤ limit) (x : f.K) :
    (compile limit s).run k x = project s k x := by
  induction h generalizing x with
  | zero => rfl
  | succ h ih =>
    rw [compile,run,project,drop_eq]
    simp only [ih,Cube.project]
    by_cases lt : h < k
    · rw [if_pos lt,if_pos (lt.trans_le le),if_pos lt,div_eq_mul_inv]
    · simp [lt]

/-- Direct evaluation for isolated points. A dropped cube closes over
the same delta used by both the normalization and the next point. -/
private def direct : {h : Nat} → Cube f h → Nat → f.K → f.K
  | 0, _, _, _ => 1
  | h+1, s, k, x =>
    let d := s.delta
    let y := direct (dropWith s d rfl) k (Cube.project d x)
    if h < k then (1-x/d)*y else y

@[csimp] private theorem direct_eq : @project = @direct := by
  funext f h s k x
  induction h generalizing x with
  | zero => rfl
  | succ h ih =>
    rw [project,direct,drop_eq]
    simp only [ih]
    split <;> simp

end PrefixPlan

/-- At the point for row a in the coset u+s this equals one exactly
when a and target agree on their lowest k coordinates. -/
def prefixValue (s : Cube f h) (u : f.K) (k : Nat) (target : VectorBits h) (x : f.K) : f.K :=
  project (reversed s) k (x - (s.point target + u))

theorem PrefixPlan.run_eq (s : Cube f h) (u : f.K) (limit k : Nat) (le : k ≤ limit)
    (target : VectorBits h) (x : f.K) :
    (PrefixPlan.prepare s limit).run k (x-(s.point target + u)) = prefixValue s u k target x :=
  PrefixPlan.compile_run (reversed s) _ _ le _

abbrev Match (k : Nat) (target a : VectorBits h) :=
  ∀ i : Fin h, i.val < k → a i = target i

theorem prefix_point (s : Cube f h) (u : f.K) (k : Nat) (target a : VectorBits h) :
    prefixValue s u k target (s.point a + u) = if Match k target a then 1 else 0 := by
  let v := xorBits a target ∘ Fin.rev
  have pt : s.point a + u - (s.point target + u) = (reversed s).point v := by
    have neg : -s.point target = s.point target := neg_eq_of_add_eq_zero_right (f.cancel _)
    rw [add_sub_add_right_eq_sub,sub_eq_add_neg,neg,← s.add]
    apply congrArg s.point
    funext i
    simp [v]
  have binary (b c : Bool) : xor b c = false ↔ b = c := by cases b <;> cases c <;> decide
  have iff : Clear k v ↔ Match k target a := by
    constructor
    · intro ok i lt
      have h := ok i.rev (by simpa)
      simpa [v,xorBits,binary] using h
    · intro ok i lt
      exact (binary _ _).mpr (ok i.rev lt)
  rw [prefixValue,pt,project_point]
  simp only [iff]

theorem prefix_poly (s : Cube f h) (u : f.K) (k : Nat) (target : VectorBits h) :
    ∃ p : f.K[X], p.natDegree < 2^h ∧ ∀ x, prefixValue s u k target x = p.eval x := by
  obtain ⟨p,degree,ev⟩ := project_poly (reversed s) k
  refine ⟨p.comp (X-C (s.point target+u)),by rw [natDegree_comp,natDegree_X_sub_C,Nat.mul_one]; exact degree,?_⟩
  simp [prefixValue,ev,eval_comp]

end Uxn.ZK.Proof.Universal.Adjacent

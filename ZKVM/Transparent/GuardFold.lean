import ZKVM.Transparent.OctetProduct
import ZKVM.Proof.Universal.Guard

/-! A controller arm uses the same selector on every equation. Evaluate
the unweighted equations first. A single multiplication then applies
the selector to the whole arm, including at non-Boolean points. -/
namespace Uxn.ZK.Transparent.GuardFold
open Proof.Universal Proof.Universal.Geometry Proof.Universal.Controller

variable {K : Type} [Field K] {n : Nat} {z : K}

structure Plan (z : K) where
  evaluator : Evaluation z
  powers : Vector K 256
  correct : ∀ i : Fin 256, powers[i.val] = z^i.val

private def power (p : Plan z) (i : Nat) :=
  if h : i < 256 then p.powers[i] else z^i

private theorem power_eq (p : Plan z) (i : Nat) : power p i = z^i := by
  unfold power
  split
  · exact p.correct ⟨i,‹_›⟩
  · rfl

@[noinline] def prepare {c h : Nat} (z : Scalar c h) : Plan z :=
  ⟨OctetProduct.prepare z, Vector.ofFn (fun i => z^i.val),fun i => Vector.getElem_ofFn i.isLt⟩

private theorem append (z : K) (xs ys : List K) :
    fold z (xs ++ ys) = fold z xs + z^xs.length * fold z ys := by
  induction xs with
  | nil => simp [fold]
  | cons x xs ih =>
    rw [List.cons_append,fold,fold,ih,List.length_cons,pow_succ']
    ring

private theorem scale (z a : K) (xs : List K) :
    fold z (xs.map (a * ·)) = a * fold z xs := by
  induction xs with
  | nil => simp [fold]
  | cons x xs ih =>
    rw [List.map_cons,fold,fold,ih]
    ring

variable (p : Plan z) (weights : Fin n → K) (cases : Fin n → List K)

private def branch (i : Fin n) (rest : K) : K :=
  let xs := cases i
  weights i * p.evaluator.run xs + power p xs.length * rest

private theorem branches (is : List (Fin n)) (ys : List K) :
    is.foldr (branch p weights cases) (fold z ys) =
      fold z ((is.flatMap fun i => (cases i).map (weights i * ·)) ++ ys) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [List.foldr_cons,ih,List.flatMap_cons,List.append_assoc,append z (List.map _ (cases i)),
      scale,List.length_map,branch,power_eq,Evaluation.correct]

def guard (rest : K) :=
  ((∑ i, weights i) - 1) + z * (List.finRange n).foldr (branch p weights cases) rest

theorem guard_eq (ys : List K) :
    guard p weights cases (fold z ys) = fold z (Guard.test weights cases ++ ys) := by
  rw [guard,branches,Guard.test,List.cons_append,fold]

inductive Part (K : Type) where
  | terms (xs : List K)
  | guarded {m : Nat} (selector : Fin m → K) (arms : Fin m → List K)
  | join (first second : Part K)

def Part.list : Part K → List K
  | .terms xs => xs
  | .guarded ws cs => Guard.test ws cs
  | .join a b => a.list ++ b.list

private def Part.extend : Part K → K → K
  | .terms xs, t => p.evaluator.run (xs ++ [t])
  | .guarded ws cs, t => guard p ws cs t
  | .join a b, t => Part.extend a (Part.extend b t)

private theorem Part.extend_eq (a : Part K) (ys : List K) :
    Part.extend p a (fold z ys) = fold z (a.list ++ ys) := by
  induction a generalizing ys with
  | terms xs =>
    rw [Part.extend,Evaluation.correct,list,append,append z xs ys]
    simp [fold]
  | guarded ws cs => exact guard_eq p ws cs ys
  | join a b l r =>
    rw [Part.extend,r,l,list,List.append_assoc]

def run (a : Part K) :=
  match a with
  | .terms xs => p.evaluator.run xs
  | .guarded ws cs => guard p ws cs 0
  | .join a b => Part.extend p a (run b)

theorem run_eq (a : Part K) : run p a = fold z a.list := by
  induction a with
  | terms xs => exact p.evaluator.correct _
  | guarded ws cs =>
    rw [run,Part.list]
    simpa only [List.append_nil,fold] using guard_eq p ws cs []
  | join a b _ r =>
    rw [run,r,Part.extend_eq,Part.list]

end Uxn.ZK.Transparent.GuardFold

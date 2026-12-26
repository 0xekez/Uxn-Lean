import ZKVM.Proof.Universal.Adjacent
import ZKVM.Proof.Universal.Cpu.Air

/-!
Compile one row layout to translated AIR. Slot zero evaluates the local
quadratic residuals once, plus the two linear endpoint checks gated by
their public selectors. Other translations only move linear port values.
No polynomial or domain table appears in the executable checker.
-/
namespace Uxn.ZK.Proof.Universal.AdjacentAir
open Cpu.Air Geometry Adjacent Polynomial
variable {K : Type} [Field K] {c h k l d a : Nat}

structure Block (K : Type) [Field K] (k d a : Nat) where
  run : K → Lane K k → List K
  count : Nat
  bounded : ∀ x r, (run x r).length ≤ count
  degree : ∀ p : Lane K[X] k, Bounded d p →
    ∃ qs : List K[X], (∀ q ∈ qs, q.natDegree ≤ a*d) ∧
      ∀ x, run x (eval x ∘ p) = qs.map (eval x)

def Block.empty : Block K k d a where
  run _ _ := []
  count := 0
  bounded _ _ := Nat.le_refl _
  degree _ _ := ⟨[],by simp,fun _ => rfl⟩

def Block.append (b c : Block K k d a) : Block K k d a where
  run x r := b.run x r ++ c.run x r
  count := b.count + c.count
  bounded x r := by
    rw [List.length_append]
    exact Nat.add_le_add (b.bounded x r) (c.bounded x r)
  degree p low := by
    obtain ⟨ps,hp,ep⟩ := b.degree p low
    obtain ⟨qs,hq,eq⟩ := c.degree p low
    exact ⟨ps ++ qs,List.forall_mem_append.mpr ⟨hp,hq⟩,fun x => by rw [ep,eq,List.map_append]⟩

structure Port (K : Type) [Field K] (k l : Nat) where
  run : Lane K k → Lane K l
  degree : ∀ d (p : Lane K[X] k), Bounded d p →
    ∃ qs : Lane K[X] l, Bounded d qs ∧ ∀ x, run (eval x ∘ p) = eval x ∘ qs

def Port.pick (wire : Fin l → Fin k) : Port K k l where
  run r := r ∘ wire
  degree _ p low := ⟨p ∘ wire,fun j => low (wire j),fun _ => rfl⟩

/-- The strict column degree bound used by `Air`, in inclusive form. -/
def budget (h : Nat) := 2 * 2^h - 1

structure Layout (c h k l : Nat) where
  body : Block (Scalar c h) k (budget h) 2
  entry : Block (Scalar c h) k (budget h) 1
  exit : Block (Scalar c h) k (budget h) 1
  input : Port (Scalar c h) k l
  output : Port (Scalar c h) k l

namespace Layout
variable (v : Layout c h k l)

def count := max (v.body.count + v.entry.count + v.exit.count) l

def same (x : Scalar c h) (r : Lane (Scalar c h) k) : List (Scalar c h) :=
  let lo := first c h x
  let hi := last c h x
  v.body.run x r ++ (v.entry.run x r).map (lo * ·) ++ (v.exit.run x r).map (hi * ·)

def link (i : Fin h) (x : Scalar c h) (r s : Lane (Scalar c h) k) : List (Scalar c h) :=
  let gate := carry c i x
  let out := v.output.run r
  let input := v.input.run s
  List.ofFn fun j => gate * (out j - input j)

def run : Fin (h+1) → Scalar c h → Lane (Scalar c h) k → Lane (Scalar c h) k → List (Scalar c h) :=
  Fin.cases (fun x r _ => v.same x r) v.link

theorem bounded (i : Fin (h+1)) (x : Scalar c h) (r s : Lane (Scalar c h) k) :
    (v.run i x r s).length ≤ v.count := by
  cases i using Fin.cases with
  | zero =>
    simp only [run,Fin.cases_zero,same,List.length_append,List.length_map]
    exact (Nat.add_le_add (Nat.add_le_add (v.body.bounded x r) (v.entry.bounded x r))
      (v.exit.bounded x r)).trans (le_max_left ..)
  | succ i =>
    simp only [run,Fin.cases_succ,link,List.length_ofFn]
    exact le_max_right ..

private theorem gate_degree {q : K[X]} (size : q.natDegree < 2^h) {ps : List K[X]}
    (small : ∀ p ∈ ps, p.natDegree ≤ 1*budget h) :
    ∀ p ∈ ps.map (q * ·), p.natDegree < 4 * 2^h := by
  intro p hp
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
  have := small r hr
  unfold budget at this
  exact lt_of_le_of_lt natDegree_mul_le (by omega)

theorem same_degree (p : Lane (Scalar c h)[X] k) (low : Bounded (budget h) p) :
    ∃ qs : List (Scalar c h)[X], (∀ q ∈ qs, q.natDegree < 4 * 2^h) ∧
      ∀ x, v.same x (eval x ∘ p) = qs.map (eval x) := by
  obtain ⟨ps,bp,ep⟩ := v.body.degree p low
  obtain ⟨rs,br,er⟩ := v.entry.degree p low
  obtain ⟨ss,bs,es⟩ := v.exit.degree p low
  obtain ⟨lo,bl,el⟩ := first_poly c h
  obtain ⟨hi,bh,eh⟩ := last_poly c h
  refine ⟨ps ++ rs.map (lo * ·) ++ ss.map (hi * ·),?_,?_⟩
  · simp only [List.forall_mem_append]
    refine ⟨⟨?_,gate_degree bl br⟩,gate_degree bh bs⟩
    intro q hq
    have := bp q hq
    have := Nat.two_pow_pos h
    unfold budget at *
    omega
  · intro x
    simp only [same,ep,er,es,el,eh,List.map_append,List.map_map]
    simp only [Function.comp_def,eval_mul]

theorem link_degree (i : Fin h) (δ : Scalar c h)
    (p : Lane (Scalar c h)[X] k) (low : Bounded (budget h) p) :
    ∃ qs : List (Scalar c h)[X], (∀ q ∈ qs, q.natDegree < 4 * 2^h) ∧
      ∀ x, v.link i x (eval x ∘ p) (eval (x+δ) ∘ p) = qs.map (eval x) := by
  obtain ⟨out,bo,eo⟩ := v.output.degree _ _ low
  obtain ⟨ins,bi,ei⟩ := v.input.degree _ _ low
  obtain ⟨g,bg,eg⟩ := carry_poly c i
  refine ⟨List.ofFn (fun j => g * (out j - (ins j).comp (X + C δ))),?_,?_⟩
  · intro q hq
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hq
    have shifted : ((ins j).comp (X + C δ)).natDegree ≤ budget h := by
      rw [natDegree_comp,natDegree_X_add_C,Nat.mul_one]
      exact bi j
    have := degree_sub (bo j) shifted
    unfold budget at this
    exact lt_of_le_of_lt natDegree_mul_le (by omega)
  · intro x
    simp only [link,eo,ei,eg,List.map_ofFn]
    simp only [Function.comp_def,eval_mul,eval_sub,eval_comp,
      eval_add,eval_X,eval_C]

/-- One projection schedule serves both endpoint checks and every
binary carry. The centers are fixed by the private grid. -/
structure Selectors (c h : Nat) where
  plan : PrefixPlan (Scalar c h)
  lo : Scalar c h
  hi : Scalar c h
  center : Vector (Scalar c h) h

def prepare (c h : Nat) : Selectors c h where
  plan := PrefixPlan.prepare (Constraint.subspace c 0 (h+1)) h
  lo := (grid c (slots h)).privatePoint (fun _ => false)
  hi := (grid c (slots h)).privatePoint (fun _ => true)
  center := Vector.ofFn (fun i => (grid c (slots h)).privatePoint (slots h i.castSucc))

def preparedSame (w : Selectors c h) (x : Scalar c h) (r : Lane (Scalar c h) k) :=
  let lo := w.plan.run h (x - w.lo)
  let hi := w.plan.run h (x - w.hi)
  v.body.run x r ++ (v.entry.run x r).map (lo * ·) ++ (v.exit.run x r).map (hi * ·)

def preparedLink (w : Selectors c h) (i : Fin h) (x : Scalar c h)
    (r s : Lane (Scalar c h) k) : List (Scalar c h) :=
  let gate := w.plan.run (i.val+1) (x - w.center[i.val])
  let out := v.output.run r
  let input := v.input.run s
  List.ofFn fun j => gate * (out j - input j)

theorem preparedSame_eq (x : Scalar c h) (r : Lane (Scalar c h) k) :
    v.preparedSame (prepare c h) x r = v.same x r := by
  have edge (a : Row h) :
      (prepare c h).plan.run h (x - (grid c (slots h)).privatePoint a) =
      selector c h h a x :=
    PrefixPlan.run_eq (Constraint.subspace c 0 (h+1)) _ _ _ le_rfl _ _
  change v.body.run x r ++ (v.entry.run x r).map
    ((prepare c h).plan.run h (x - (grid c (slots h)).privatePoint (fun _ => false)) * ·) ++
    (v.exit.run x r).map
    ((prepare c h).plan.run h (x - (grid c (slots h)).privatePoint (fun _ => true)) * ·) = _
  rw [edge,edge]
  rfl

theorem preparedLink_eq (i : Fin h) (x : Scalar c h) (r s : Lane (Scalar c h) k) :
    v.preparedLink (prepare c h) i x r s = v.link i x r s := by
  have gate : (prepare c h).plan.run (i.val+1) (x - (prepare c h).center[i.val]) =
      carry c i x := by
    simp only [prepare,Vector.getElem_ofFn]
    exact PrefixPlan.run_eq (Constraint.subspace c 0 (h+1)) _ _ _ i.isLt _ _
  simp only [preparedLink,gate,link]

/-- A value wrapper keeps the compiler from eta-expanding the plan
constructor into the loop over evaluation points. -/
private abbrev packedRun := (v.run, ())

@[noinline] private def fastRun :
    (Fin (h+1) → Scalar c h → Lane (Scalar c h) k → Lane (Scalar c h) k → List (Scalar c h)) × Unit :=
  let w := prepare c h
  (Fin.cases (fun x r _ => v.preparedSame w x r) (v.preparedLink w), ())

@[csimp] private theorem run_eq : @packedRun = @fastRun := by
  funext c h k l v
  refine Prod.ext ?_ rfl
  funext i x r s
  cases i using Fin.cases with
  | zero => simp only [run,fastRun,Fin.cases_zero,preparedSame_eq]
  | succ i => simp only [run,fastRun,Fin.cases_succ,preparedLink_eq]

def air : Air (grid c (slots h)) (Fin k) where
  run := v.packedRun.1
  count := v.count
  bounded := v.bounded
  degree i p low := by
    rw [Geometry.size] at low ⊢
    have bp : Bounded (budget h) p := fun j => Nat.le_sub_one_of_lt (low j)
    cases i using Fin.cases with
    | zero => exact v.same_degree p bp
    | succ i => exact v.link_degree i _ p bp

end Layout
end Uxn.ZK.Proof.Universal.AdjacentAir

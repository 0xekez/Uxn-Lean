import ZKVM.Proof.Universal.AdjacentAir.Core

/-! A disjunction of systems of affine equations costs one column per
alternative. Weights sum to one. A nonzero weight forces every equation
of the corresponding case, so no pairwise exclusion gates are needed. -/
namespace Uxn.ZK.Proof.Universal.Controller
open Cpu.Air Polynomial AdjacentAir
variable {K : Type} [Field K] {n k d : Nat}

structure Form (K : Type) [Field K] (k : Nat) where
  run : Lane K k → K
  degree : ∀ {d : Nat} (p : Lane K[X] k), Bounded d p →
    ∃ q : K[X], q.natDegree ≤ d ∧ ∀ t, run (eval t ∘ p) = eval t q

namespace Form

def atRow (r : Lane K k) (a : Form K k) := a.run r

def wire (j : Fin k) : Form K k where
  run r := r j
  degree p low := ⟨p j,low j,fun _ => rfl⟩

def const (a : K) : Form K k where
  run _ := a
  degree _ _ := ⟨C a,by simp,by simp⟩

instance : Zero (Form K k) := ⟨const 0⟩
instance : One (Form K k) := ⟨const 1⟩

def add (a b : Form K k) : Form K k where
  run r := a.run r + b.run r
  degree p low := by
    obtain ⟨q,h,e⟩ := a.degree p low
    obtain ⟨s,l,f⟩ := b.degree p low
    exact ⟨q+s,(natDegree_add_le ..).trans (max_le h l),by simp [e,f]⟩

def sub (a b : Form K k) : Form K k where
  run r := a.run r - b.run r
  degree p low := by
    obtain ⟨q,h,e⟩ := a.degree p low
    obtain ⟨s,l,f⟩ := b.degree p low
    exact ⟨q-s,degree_sub h l,by simp [e,f]⟩

instance : Add (Form K k) := ⟨add⟩
instance : Sub (Form K k) := ⟨sub⟩

@[simp] theorem at_wire (r : Lane K k) (i : Fin k) : atRow r (wire i) = r i := rfl
@[simp] theorem at_zero (r : Lane K k) : atRow r 0 = 0 := rfl
@[simp] theorem at_one (r : Lane K k) : atRow r 1 = 1 := rfl
@[simp] theorem at_add (r : Lane K k) (a b : Form K k) :
    atRow r (a+b) = atRow r a + atRow r b := rfl
@[simp] theorem at_sub (r : Lane K k) (a b : Form K k) :
    atRow r (a-b) = atRow r a - atRow r b := rfl

end Form

namespace Guard

def test [CommRing R] (weights : Lane R n) (cases : Fin n → List R) :=
  ((∑ i, weights i) - 1) ::
    (List.finRange n).flatMap fun i => (cases i).map (weights i * ·)

theorem pass (weights : Lane K n) (cases : Fin n → List K) :
    Vanish (test weights cases) ↔
      (∑ i, weights i) = 1 ∧ ∀ i, weights i ≠ 0 → Vanish (cases i) := by
  constructor
  · intro h
    refine ⟨sub_eq_zero.mp (h _ List.mem_cons_self),?_⟩
    intro i nz x mem
    have := h _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,
      List.mem_map.mpr ⟨x,mem,rfl⟩⟩))
    exact (mul_eq_zero.mp this).resolve_left nz
  · rintro ⟨total,hit⟩ x mem
    rcases List.mem_cons.mp mem with rfl|rest
    · exact sub_eq_zero.mpr total
    obtain ⟨i,_,found⟩ := List.mem_flatMap.mp rest
    obtain ⟨a,inside,rfl⟩ := List.mem_map.mp found
    by_cases zero : weights i = 0
    · rw [zero,zero_mul]
    · rw [hit i zero a inside,mul_zero]

theorem selected {w : Lane K n} {cs : Fin n → List K} (h : Vanish (test w cs)) :
    ∃ i, Vanish (cs i) := by
  obtain ⟨total,hit⟩ := (pass ..).mp h
  by_contra! no
  have allZero (i : Fin n) : w i = 0 := by
    by_contra ne
    exact no i (hit i ne)
  simp [allZero] at total

def pick [Zero R] [One R] (i : Fin n) : Lane R n := fun j => if j = i then 1 else 0

theorem honest {cs : Fin n → List K} {i : Fin n} (h : Vanish (cs i)) :
    Vanish (test (pick i) cs) := by
  rw [pass]
  constructor
  · simp [pick]
  · intro j nz
    have eq : j = i := by simpa [pick] using nz
    exact eq.symm ▸ h

def count (cs : Fin n → List (Form K k)) :=
  ((List.finRange n).flatMap cs).length + 1

def run (w : Lane (Form K k) n) (cs : Fin n → List (Form K k)) (r : Lane K k) :=
  test (Form.atRow r ∘ w) (fun i => (cs i).map (Form.atRow r))

theorem size (w : Lane (Form K k) n) (cs : Fin n → List (Form K k)) (r : Lane K k) :
    (run w cs r).length = count cs := by
  simp [run,test,count,List.flatMap_def,List.length_flatten,List.map_map,Function.comp_def]

theorem limit {cs : Fin n → List (Form K k)} {bound : Nat}
    (h : ∀ i, (cs i).length ≤ bound) : count cs ≤ n*bound+1 := by
  unfold count
  rw [List.flatMap_def,List.length_flatten]
  apply Nat.add_le_add_right
  refine le_trans (List.sum_le_card_nsmul _ bound ?_) ?_
  · intro a mem
    obtain ⟨_,m,rfl⟩ := List.mem_map.mp mem
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
    exact h _
  · simp

private theorem list (cs : List (Form K k)) (p : Lane K[X] k) (low : Bounded d p) :
    ∃ qs : List K[X], (∀ x ∈ qs, x.natDegree ≤ d) ∧
      ∀ t, cs.map (Form.atRow (eval t ∘ p)) = qs.map (eval t) := by
  induction cs with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons a cs ih =>
    obtain ⟨q,h,e⟩ := a.degree p low
    obtain ⟨qs,l,f⟩ := ih
    exact ⟨q::qs,by simp [h]; exact l,fun t => by
      rw [List.map_cons,List.map_cons,f]
      exact congrArg (· :: _) (e t)⟩

private theorem quadratic (w : Lane K[X] n) (cs : Fin n → List K[X])
    (low : Bounded d w) (small : ∀ i x, x ∈ cs i → x.natDegree ≤ d) :
    Quadratic d (test w cs) := by
  intro x mem
  rcases List.mem_cons.mp mem with rfl|rest
  · exact le_trans (degree_sub (natDegree_sum_le_of_forall_le _ _ fun i _ => low i)
      (by simp)) (Nat.le_add_right ..)
  obtain ⟨i,_,h⟩ := List.mem_flatMap.mp rest
  obtain ⟨a,inside,rfl⟩ := List.mem_map.mp h
  exact natDegree_mul_le.trans (Nat.add_le_add (low i) (small i a inside))

def block (w : Lane (Form K k) n) (cs : Fin n → List (Form K k)) (d : Nat) :
    Block K k d 2 where
  run _ := run w cs
  count := count cs
  bounded _ r := (size w cs r).le
  degree p low := by
    choose u deg same using fun i => (w i).degree p low
    choose v small mapped using fun i => list (cs i) p low
    refine ⟨test u v,?_,?_⟩
    · rw [two_mul]
      exact quadratic u v deg small
    · intro t
      have left : Form.atRow (eval t ∘ p) ∘ w = eval t ∘ u := funext fun i => same i t
      have right : (fun i => (cs i).map (Form.atRow (eval t ∘ p))) =
          fun i => (v i).map (eval t) := funext fun i => mapped i t
      rw [run,left,right]
      simp [test,List.map_flatMap,List.map_map,Function.comp_def,eval_finsetSum]

end Guard
end Uxn.ZK.Proof.Universal.Controller

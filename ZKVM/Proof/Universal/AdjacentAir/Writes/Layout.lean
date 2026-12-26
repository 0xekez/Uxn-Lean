import ZKVM.Proof.Universal.AdjacentAir.Writes.Event

/-!
Two auxiliary cells per row and a single link to the next row.
The public length guard rules out impossible oversized statements
before invoking a polynomial degree bound. The starting sentinel,
public fingerprint and length guard are constant across all rows.
-/
namespace Uxn.ZK.Proof.Universal.AdjacentAir.Writes
open Geometry Proximity Cpu.Air Polynomial Adjacent
variable {K : Type} [Field K] {c h k : Nat}

def body (events : Port K k 10) (scan : Port K k 2) (basis : Lane K 9)
    (alpha : K) (d : Nat) : Block K k d 2 where
  run _ r := [(scan.run r) 1 - advance basis alpha (events.run r) ((scan.run r) 0)]
  count := 1
  bounded _ _ := le_rfl
  degree p low := by
    obtain ⟨u,hu,eu⟩ := events.degree d p low
    obtain ⟨z,hz,ez⟩ := scan.degree d p low
    refine ⟨[z 1 - advance (C ∘ basis) (C alpha) u (z 0)],?_,?_⟩
    · intro v hit
      obtain rfl := List.mem_singleton.mp hit
      rw [two_mul]
      exact degree_sub ((hz _).trans (Nat.le_add_right ..)) (degree_advance _ _ hu (hz _))
    · intro x
      simp only [ez,eu,Function.comp_apply,List.map_singleton,eval_sub,eval_advance]

def endpoint (scan : Port K k 2) (i : Fin 2) (target : K) (d : Nat) : Block K k d 1 where
  run _ r := [(scan.run r) i - target]
  count := 1
  bounded _ _ := le_rfl
  degree p low := by
    obtain ⟨z,hz,ez⟩ := scan.degree d p low
    refine ⟨[z i - C target],?_,?_⟩
    · intro v hit
      obtain rfl := List.mem_singleton.mp hit
      rw [one_mul]
      exact degree_sub (hz _) (by simp)
    · intro x
      simp only [ez,Function.comp_apply,List.map_singleton,eval_sub,eval_C]

def guardLength (K : Type) [Field K] (h k len d : Nat) : Block K k d 1 where
  run _ _ := [if len ≤ 2^h then 0 else 1]
  count := 1
  bounded _ _ := le_rfl
  degree _ _ := by
    refine ⟨[C (if len ≤ 2^h then (0 : K) else 1)],?_,?_⟩
    · split_ifs <;> simp
    · intro x; split_ifs <;> simp

def edge (scan : Port K k 2) (i : Fin 2) : Port K k 1 where
  run r _ := scan.run r i
  degree d p low := by
    obtain ⟨z,hz,ez⟩ := scan.degree d p low
    exact ⟨fun _ => z i,fun _ => hz i,fun x => by rw [ez]; rfl⟩

variable (events : Port (Scalar c h) k 10) (scan : Port (Scalar c h) k 2)
    (alpha : Scalar c h) (ys : List Host.Write)

def layout : Layout c h k 1 where
  body := body events scan (MemoryAir.basis (FieldAt c h) 9) alpha (budget h)
  entry := endpoint scan 0 1 (budget h)
  exit := (endpoint scan 1 (digest (FieldAt c h) alpha ys) (budget h)).append
    (guardLength _ h k ys.length (budget h))
  input := edge scan 0
  output := edge scan 1

theorem count : (layout events scan alpha ys).count = 4 := rfl

abbrev Samples (h : Nat) := Lane (Option Host.Write) (2^h)

variable (m : Matrix c h k) (xs : Samples h)

def Linked := ∀ i, Typed (events.run (read m i)) (xs i)

def before (i : Fin (2^h)) := scan.run (read m i) 0
def after (i : Fin (2^h)) := scan.run (read m i) 1

def Connected : Prop :=
  before scan m (start h) = 1 ∧
  ∀ i : Fin (2^h), ∀ next : i.val + 1 < 2^h,
    after scan m i = before scan m ⟨i.val+1,next⟩

theorem valid_iff (typed : Linked events m xs) :
    (layout events scan alpha ys).air.Valid m ↔ Connected scan m ∧
    (∀ i, after scan m i = step (FieldAt c h) alpha (before scan m i) (xs i)) ∧
    after scan m (stop h) = digest (FieldAt c h) alpha ys ∧ ys.length ≤ 2^h := by
  rw [Layout.valid_iff,Layout.Sequential]
  simp only [layout,body,endpoint,Block.append,guardLength,edge,before,after,Connected,
    Vanish,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,
    List.cons_append,List.nil_append,sub_eq_zero,fun i => (typed i).advance_eq]
  have gate : ((if ys.length ≤ 2^h then 0 else 1 : Scalar c h) = 0) ↔ ys.length ≤ 2^h := by
    by_cases ok : ys.length ≤ 2^h <;> simp [ok]
  rw [gate]
  constructor
  · rintro ⟨updates,left,⟨right,len⟩,links⟩
    exact ⟨⟨left,fun i next => congrFun (links i next) 0⟩,updates,right,len⟩
  · rintro ⟨⟨left,links⟩,updates,right,len⟩
    exact ⟨updates,left,⟨right,len⟩,fun i next => funext fun _ => links i next⟩

end Uxn.ZK.Proof.Universal.AdjacentAir.Writes

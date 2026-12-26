import ZKVM.Proof.Universal.AdjacentAir.Core

/-!
The AIR accepts exactly the ordered rows satisfying the local block,
the first and last boundary blocks, and all adjacent port equalities.
The statement quantifies over every proposed matrix, including tables
with a single row and interfaces of width zero.
-/
namespace Uxn.ZK.Proof.Universal.AdjacentAir
open Cpu.Air Geometry Adjacent
variable {c h k l : Nat}

abbrev Matrix (c h k : Nat) := Mat (Fin k) (Row h) (Scalar c h)

def read (m : Matrix c h k) (n : Fin (2^h)) : Lane (Scalar c h) k :=
  fun j => m j (row h n)

def point (c h : Nat) (n : Fin (2^h)) := (grid c (slots h)).privatePoint (row h n)

namespace Layout
variable (v : Layout c h k l) (m : Matrix c h k)

/-- The ordinary sequential meaning of the layout. -/
def Sequential : Prop :=
  (∀ n, Vanish (v.body.run (point c h n) (read m n))) ∧
  Vanish (v.entry.run (point c h (start h)) (read m (start h))) ∧
  Vanish (v.exit.run (point c h (stop h)) (read m (stop h))) ∧
  ∀ (n : Fin (2^h)) (next : n.val+1 < 2^h),
    v.output.run (read m n) = v.input.run (read m ⟨n.val+1,next⟩)

private theorem guard_iff {K : Type} [Field K] (p : Prop) [Decidable p] (xs : List K) :
    Vanish (xs.map ((if p then 1 else 0 : K) * ·)) ↔ (p → Vanish xs) := by
  by_cases ok : p
  · simp [ok]
  · simp [ok,Vanish]

theorem same_iff (n : Fin (2^h)) :
    Vanish (v.air.values m 0 (row h n)) ↔
    Vanish (v.body.run (point c h n) (read m n)) ∧
    (n = start h → Vanish (v.entry.run (point c h n) (read m n))) ∧
    (n = stop h → Vanish (v.exit.run (point c h n) (read m n))) := by
  change Vanish (v.same (point c h n) (read m n)) ↔ _
  simp only [same,point,first_point,last_point,vanish_append,guard_iff,and_assoc]

theorem link_iff :
    (∀ (i : Fin h) a, Vanish (v.air.values m i.succ a)) ↔
      ∀ (n : Fin (2^h)) (next : n.val+1 < 2^h),
        v.output.run (read m n) = v.input.run (read m ⟨n.val+1,next⟩) := by
  let out (j : Fin l) (a : Row h) := v.output.run (fun b => m b a) j
  let input (j : Fin l) (a : Row h) := v.input.run (fun b => m b a) j
  have atRow (i : Fin h) (a : Row h) :
      Vanish (v.air.values m i.succ a) ↔
        ∀ j, carry c i ((grid c (slots h)).privatePoint a) *
          (out j a - input j ((grid c (slots h)).source i.succ a)) = 0 := vanish_ofFn
  constructor
  · intro ok n next
    funext j
    exact (adjacent_iff c (out j) (input j)).mp (fun i a => (atRow i a).mp (ok i a) j) n next
  · intro ok i a
    exact (atRow i a).mpr fun j =>
      (adjacent_iff c (out j) (input j)).mpr (fun n next => congrFun (ok n next) j) i a

theorem valid_iff : v.air.Valid m ↔ v.Sequential m := by
  constructor
  · intro ok
    have main (n) := (v.same_iff m n).mp (ok 0 _)
    exact ⟨fun n => (main n).1, (main _).2.1 rfl,(main _).2.2 rfl,
      (v.link_iff m).mp (fun i => ok i.succ)⟩
  · rintro ⟨body,entry,exit,links⟩ i a
    cases i using Fin.cases with
    | zero =>
      obtain ⟨n,rfl⟩ := (order h).surjective a
      exact (v.same_iff m n).mpr ⟨body n,fun eq => eq.symm ▸ entry,fun eq => eq.symm ▸ exit⟩
    | succ i => exact (v.link_iff m).mpr links i a

end Layout
end Uxn.ZK.Proof.Universal.AdjacentAir

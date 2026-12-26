import ZKVM.Proof.Universal.AdjacentAir.Writes.Witness

/-!
The exceptional set is determined by the committed write sequence
and the public output alone. All auxiliary columns and proposed scan
values may be chosen adaptively after the first field challenge.
-/
namespace Uxn.ZK.Proof.Universal.AdjacentAir.Writes
open Geometry Proximity Cpu.Air Adjacent

variable {c h k l : Nat} (xs : Samples h) (ys : List Host.Write)

theorem exceptions (wide : 9 ≤ (FieldAt c h).width) (bad : writes xs ≠ ys) :
    ∃ points : Finset (Scalar c h), points.card ≤ 2^h ∧
      ∀ (alpha : Scalar c h) {k : Nat} (events : Port (Scalar c h) k 10)
        (scan : Port (Scalar c h) k 2) (m : Matrix c h k),
        Linked events m xs → (layout events scan alpha ys).air.Valid m → alpha ∈ points := by
  by_cases le : ys.length ≤ 2^h
  · obtain ⟨points,small,hit⟩ := roots (FieldAt c h) wide bad
    refine ⟨points,small.trans (max_le (length xs) le),?_⟩
    intro alpha k events scan m link valid
    exact hit alpha ((checked_iff xs events scan m ys alpha link).mp valid).2.1
  · refine ⟨∅,by simp,?_⟩
    intro alpha k events scan m link valid
    exact (le ((checked_iff xs events scan m ys alpha link).mp valid).2.2).elim

/-- Lift a fixed event projection to a matrix extended by arbitrary new columns. -/
def lift (l : Nat) (events : Port (Scalar c h) k 10) : Port (Scalar c h) (k+l) 10 where
  run w := events.run (w ∘ Fin.castAdd l)
  degree d p low := events.degree d (p ∘ Fin.castAdd l) (fun _ => low _)

theorem Linked.append {events : Port (Scalar c h) k 10} {m : Matrix c h k}
    (link : Linked events m xs) (aux : Matrix c h l) :
    Linked (lift l events) (Fin.append m aux) xs := by
  intro i
  have eq : read (Fin.append m aux) i ∘ Fin.castAdd l = read m i := by
    funext j
    simp only [Function.comp_apply,read,Fin.append_left]
  rw [lift]
  dsimp only
  rw [eq]
  exact link i

theorem binding (events : Port (Scalar c h) k 10) (m : Matrix c h k)
    (link : Linked events m xs) (wide : 9 ≤ (FieldAt c h).width) :
    ∃ points : Finset (Scalar c h), points.card ≤ 2^h ∧
      ∀ alpha ∉ points, ∀ {l : Nat} (scan : Port (Scalar c h) (k+l) 2) (aux : Matrix c h l),
        (layout (lift l events) scan alpha ys).air.Valid (Fin.append m aux) → writes xs = ys := by
  by_cases yes : writes xs = ys
  · exact ⟨∅,by simp,fun _ _ _ _ _ _ => yes⟩
  obtain ⟨points,small,hit⟩ := exceptions xs ys wide yes
  refine ⟨points,small,?_⟩
  intro alpha safe l scan aux valid
  exact (safe (hit alpha _ _ _ (link.append xs aux) valid)).elim

def columns (r : Trace (Scalar c h) h) : Matrix c h 2 :=
  fun j a => Trace.pair r (index a) j

def appended (c h k : Nat) : Port (Scalar c h) (k+2) 2 := Port.pick (Fin.natAdd k)

theorem stores (m : Matrix c h k) (r : Trace (Scalar c h) h) :
    Stored (appended c h k) (Fin.append m (columns r)) r := by
  intro i
  funext j
  simp only [appended,Port.pick,Function.comp_apply,read,Fin.append_right,columns,index_row]

theorem append_complete (events : Port (Scalar c h) k 10) (m : Matrix c h k)
    (link : Linked events m xs) (ordered : writes xs = ys) (alpha : Scalar c h) :
    (layout (lift 2 events) (appended c h k) alpha ys).air.Valid
      (Fin.append m (columns (witness (FieldAt c h) alpha xs))) :=
  complete xs _ _ _ ys alpha (link.append xs _) ordered (stores m _)

end Uxn.ZK.Proof.Universal.AdjacentAir.Writes

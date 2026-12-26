import ZKVM.Proof.Universal.AdjacentAir.Writes.Sound

/-!
The first commitment fixes the ordered write sequence without a need
to assume the CPU or memory checks have succeeded yet. Any successful
later decoding is forced to give that same sequence. This permits the
memory and public-output checks to share a single field challenge.
-/
namespace Uxn.ZK.Proof.Universal.AdjacentAir.Writes
open Geometry Proximity Cpu.Air

variable {c h k : Nat}

theorem Typed.unique (f : Binary) (wide : 9 ≤ f.width) {r : Lane f.K 10}
    {xs ys : Option Host.Write} (x : Typed r xs) (y : Typed r ys) : xs = ys := by
  cases xs with
  | none =>
    cases ys with
    | none => rfl
    | some w =>
      cases w with
      | stdout => exact (zero_ne_one (x.1.symm.trans y.1)).elim
      | stderr => exact (zero_ne_one (x.2.symm.trans y.2.1)).elim
  | some w =>
    cases ys with
    | none =>
      cases w with
      | stdout => exact (zero_ne_one (y.1.symm.trans x.1)).elim
      | stderr => exact (zero_ne_one (y.2.symm.trans x.2.1)).elim
    | some z =>
      exact congrArg some (encode_injective f wide ((x.packed f).symm.trans (y.packed f)))

theorem Linked.unique (wide : 9 ≤ (FieldAt c h).width)
    {events : Port (Scalar c h) k 10} {m : Matrix c h k}
    {xs ys : Samples h} (x : Linked events m xs) (y : Linked events m ys) : xs = ys :=
  funext fun i => (x i).unique (FieldAt c h) wide (y i)

theorem fixed (events : Port (Scalar c h) k 10) (m : Matrix c h k) (ys : List Host.Write)
    (wide : 9 ≤ (FieldAt c h).width) :
    ∃ points : Finset (Scalar c h), points.card ≤ 2^h ∧
      ∀ alpha ∉ points, ∀ {l : Nat} (scan : Port (Scalar c h) (k+l) 2)
        (aux : Matrix c h l) (xs : Samples h), Linked events m xs →
        (layout (lift l events) scan alpha ys).air.Valid (Fin.append m aux) → writes xs = ys := by
  by_cases found : ∃ xs, Linked events m xs
  · obtain ⟨xs,link⟩ := found
    obtain ⟨points,small,safe⟩ := binding xs ys events m link wide
    refine ⟨points,small,?_⟩
    intro alpha out l scan aux us typed valid
    rw [typed.unique wide link]
    exact safe alpha out scan aux valid
  · exact ⟨∅,by simp,fun _ _ _ _ _ xs typed _ => (found ⟨xs,typed⟩).elim⟩

def retirement (K : Type) [Field K] (r : Cpu.Retirement (Fin k)) : Port K k 10 :=
  Port.pick (fromCpu r)

theorem retirement_eq (K : Type) [Field K] (r : Cpu.Retirement (Fin k))
    (row : Lane K k) : (retirement K r).run row = fromCpu (r.map row) := by
  funext i
  cases i using Fin.cases with
  | zero => simp [retirement,Port.pick,fromCpu,Cpu.Retirement.map]
  | succ i =>
    cases i using Fin.cases <;> simp [retirement,Port.pick,fromCpu,Cpu.Retirement.map]

theorem retirement_typed (K : Type) [Field K] (r : Cpu.Retirement (Fin k)) (row : Lane K k)
    (t : Retire) (w : Option Host.Write) (cpu : r.map row = Cpu.Retirement.encode K t)
    (one : t.writes = w.toList) : Typed ((retirement K r).run row) w := by
  rw [retirement_eq,cpu]
  exact fromCpu_typed K t w one

end Uxn.ZK.Proof.Universal.AdjacentAir.Writes

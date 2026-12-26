import ZKVM.Proof.Universal.Relay.Defs

/-! A port vector is fixed by the first commitment. The prover supplies
its Horner evaluation in a masked column after the first challenge.
One bad edge across the entire trace suffices to bound the loss. -/
namespace Uxn.ZK.Proof.Universal.Relay
open Cpu.Air AdjacentAir Geometry Polynomial
variable {K : Type} [Field K] {c h k l d : Nat}

def sumAt (p : Port K k l) (z : K) (r : Lane K k) := fold z (List.ofFn (p.run r))

open private Air.fold_poly from ZKVM.Proof.Universal.Air in
theorem sumAt_degree (p : Port K k l) (z : K) (v : Lane K[X] k) (low : Bounded d v) :
    ∃ q : K[X], q.natDegree ≤ d ∧ ∀ x, sumAt p z (eval x ∘ v) = q.eval x := by
  obtain ⟨w,small,eq⟩ := p.degree _ v low
  obtain ⟨q,b,e⟩ := Air.fold_poly (m:=d+1) z (List.ofFn w) (by omega) (by
    intro q mem
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
    exact Nat.lt_succ_of_le (small i))
  refine ⟨q,by omega,fun x => ?_⟩
  rw [sumAt,eq,e,List.map_ofFn]

private theorem fold_linear (z g : K) (r s : Lane K l) :
    fold z (List.ofFn fun j => g * (r j - s j)) =
    g * (fold z (List.ofFn r) - fold z (List.ofFn s)) := by
  induction l with
  | zero => simp [fold]
  | succ l ih =>
    simp only [List.ofFn_succ,fold]
    rw [ih (fun j => r j.succ) (fun j => s j.succ)]
    ring

abbrev zone (c h : Nat) := grid c (Adjacent.slots h)
abbrev line (m : Matrix c h k) (a : Row h) := fun j => m j a
abbrev gate (c : Nat) (i : Fin h) (a : Row h) :=
  Adjacent.carry c i ((zone c h).privatePoint a)

namespace Pair
variable (p : Pair c h k l)

def Test (z g : Scalar c h) (r s : Lane (Scalar c h) k) :=
  g * (sumAt p.output z r - sumAt p.input z s) = 0

theorem check (z g : Scalar c h) {r s : Lane (Scalar c h) k} (ok : p.Links g r s) :
    p.Test z g r s := by
  unfold Test sumAt
  rw [← fold_linear]
  exact fold_zero _ (by
    intro x mem
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
    exact ok i)

def At (m : Matrix c h k) (enable : Fin h → Prop)
    (R : Scalar c h → Lane (Scalar c h) k → Lane (Scalar c h) k → Prop) :=
  ∀ i, enable i → ∀ a, R (gate c i a) (line m a) (line m ((zone c h).source i.succ a))

theorem exceptions (m : Matrix c h k) (enable : Fin h → Prop) :
    ∃ bad : Finset (Scalar c h), bad.card ≤ l ∧
    ∀ z ∉ bad, At m enable (p.Test z) → At m enable p.Links := by
  by_cases ok : At m enable p.Links
  · exact ⟨∅,by simp,fun _ _ _ => ok⟩
  unfold At Links at ok
  push Not at ok
  obtain ⟨i,on,a,j,ne⟩ := ok
  let r := p.output.run (line m a)
  let s := p.input.run (line m ((zone c h).source i.succ a))
  let xs := List.ofFn (fun d => gate c i a * (r d - s d))
  let cs := xs.map fun y (_ : Unit) => y
  obtain ⟨bad,bound,hit⟩ := composition_law (Scalar c h) cs
    ⟨fun _ => gate c i a * (r j - s j),
      List.mem_map.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,rfl⟩,(),ne⟩
  refine ⟨bad,by simpa [cs,xs] using bound.le,?_⟩
  intro z fresh valid
  apply False.elim ∘ fresh ∘ hit z
  intro d
  have e : fold z xs = 0 := (fold_linear z _ r s).trans (valid i on a)
  simpa [cs,Function.comp_def] using e

end Pair
end Uxn.ZK.Proof.Universal.Relay

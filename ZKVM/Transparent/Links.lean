import ZKVM.Transparent.Carry
import ZKVM.Transparent.HostFold
import ZKVM.Transparent.Panels

/-! Compute all carry selectors for a row together. The page, host,
memory and four running-product checks for a shift share one gate.
Apply it once to the linear combination of the unscaled differences. -/
namespace Uxn.ZK.Transparent.Links
open Proof.Universal Proof.Universal.Geometry Proof.Universal.Cpu.Air
open Proof.Universal.Relay
open private GuardFold.scale from ZKVM.Transparent.GuardFold
open private Ports.circuit Ports.assemble Ports.pair_eq from ZKVM.Transparent.Ports

variable {c h k : Nat}

private def links (i : Fin h) (r s : Lane (Scalar c h) (k+14)) :=
  let p := scans c h
  (if routeAt true i.succ then [r (aux k 9) - s (aux k 8)] else []) ++
    ([r (aux k 11) - s (aux k 10)] ++ ([r (aux k 13) - s (aux k 12)] ++
      List.ofFn (fun j => p.output.run (r ∘ eight k) j - p.input.run (s ∘ eight k) j)))

open Proof.Universal.AdjacentAir.Peripherals
private theorem assembled {u w : Nat} {x : PublicInput} {v : Core c h k x}
    {a : Scalar c h} (p : Evaluation a) (route : Routing v u w)
    (g : Relay.Gates c h (width h k+8)) (i : Fin h) (t : Scalar c h)
    (r s : Lane (Scalar c h) (width h k+14)) :
    (Ports.assemble p route g).run i.succ t r s =
      (links i r s).map (Adjacent.carry c i t * ·) := by
  have ne : i.succ.val ≠ 0 := by simp
  simp only [Ports.assemble,Air.append,Air.rewire,restrict,
    ne,decide_false,Bool.false_eq_true,if_false,List.nil_append,Ports.pair_eq,
    links,List.map_append,List.map_ofFn]
  rw [check_succ,check_succ,check_succ,scan_succ]
  simp only [routeAt,Bool.not_false,Bool.true_or,if_true,List.map_cons,List.map_nil]
  by_cases usePage : i.succ.val ≤ 4 <;> simp only [usePage,decide_true,decide_false] <;> rfl

variable (n : Nat) (x : PublicInput) (y : PublicOutput)
local notation "D" => Limits.depth n x
local notation "C" => uxn.cap n x y
local notation "K" => Scalar C D
local notation "W" => uxn.width n x y+14

theorem shift (a : K) (i : Fin D) (t : K) (r s : Lane K W) :
    ((Ports.accelerated n x y).gates a).run i.succ t r s =
    (links (c := C) i r s).map (Adjacent.carry C i t * ·) := by
  change (Ports.circuit n x y true a).run i.succ t r s = _
  unfold Ports.circuit
  exact assembled _ _ _ i t r s

@[noinline] private def reduction (a z : K) (plan : Evaluation z) :=
  let top := (HostFold.compute x y n a z).1
  let marks := (Carry.table C D).1
  (fun t =>
    let values := marks t
    (Fin.cases (motive := fun _ : Fin (D+1) => Lane K W → Lane K W → K) (top 0 t)
      (fun j (r s : Lane K W) =>
        values[j.val]?.getD 0 * plan.run (links (c := C) j r s)), ()), ())

def method : Panels.Method (Ports.accelerated n x y) :=
  fun u v => ⟨(reduction n x y u v (OctetProduct.prepare v)).1,by
    intro i t r s
    cases i using Fin.cases with
    | zero =>
      simp only [reduction,Fin.cases_zero,HostFold.compute_eq,Evaluation.correct]
    | succ j =>
      simp only [reduction,Carry.get,Evaluation.correct]
      erw [shift,GuardFold.scale]
      rfl⟩

end Uxn.ZK.Transparent.Links

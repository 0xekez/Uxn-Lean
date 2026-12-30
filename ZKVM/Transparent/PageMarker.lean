import ZKVM.Transparent.Ports
import ZKVM.Transparent.PageSummary

/-! At a shifted point both CPU link checks contain the same weighted
sum of the 1,605 primary wires. Compute it once. The two other port
checks use the same Horner evaluator and need no routing test here. -/
namespace Uxn.ZK.Transparent.PageMarker
open Proof.Universal Proof.Universal.Geometry Proof.Universal.Relay
open Proof.Universal.Cpu Proof.Universal.Cpu.Air Proof.Universal.Controller
open Proof.Universal.AdjacentAir Proof.Universal.AdjacentAir.Peripherals
open private GuardFold.append from ZKVM.Transparent.GuardFold
open private Ports.pair_eq Ports.assemble from ZKVM.Transparent.Ports
open private Proof.Segmented.Gates.columns from ZKVM.Proof.Segmented.Gates.Selectors

set_option maxRecDepth 4096
set_option maxHeartbeats 280000
variable {c h k l : Nat} {a : Scalar c h} (q : Evaluation a)

private def side (p : Port (Scalar c h) k l) (r : Lane (Scalar c h) k) :=
  q.run (List.ofFn (p.run r))

private theorem side_eq (p : Port (Scalar c h) k l) (r : Lane (Scalar c h) k) :
    side q p r = sumAt p a r := Evaluation.correct _ _

private def halves (p : Relay.Pair c h k l) (i j : Fin 14)
    (r : Lane (Scalar c h) (k+14)) :=
  [r (aux k i) - side q p.input (r ∘ front k),r (aux k j) - side q p.output (r ∘ front k)]

private theorem parts (u : PageSummary.Part c h 96) (w : PageSummary.Part c h 43)
    (r : Lane (Scalar c h) PageUnit.width) :
    side q u r + a^96 * side q (PageSummary.mainPort c h) r + (a^96*a^1605) * side q w r =
    sumAt ((u.append (PageSummary.mainPort c h)).append w) a r := by
  simp only [side,Evaluation.correct,sumAt,Port.append,List.ofFn_fin_append,GuardFold.append,
    List.length_append,List.length_ofFn,pow_add]

variable (x : PublicInput) (y : PublicOutput)
local notation "K" => Scalar c h
local notation "M" => width h (Grid.width x)

@[noinline] private def page :=
  let u := PageSummary.product c h
  let w := PageSummary.signals c h
  let e := a^96
  let f := e*a^1605
  (fun r : Lane K (M+14) =>
    let s := ((r ∘ front M) ∘ coreWire h (Grid.width x)) ∘ Grid.first x
    let common := e * side q (PageSummary.mainPort c h) s
    [r (aux M 8) - (side q u.input s + common + f * side q w.input s),
     r (aux M 9) - (side q u.output s + common + f * side q w.output s)], ())

private theorem page_eq (t : K) (r s : Lane K (M+14)) :
    (page q x).1 r = (check (pagePort (route c h x y)) a 8 9 true).run 0 t r s := by
  simp only [page,parts,check_zero,sumAt,pagePort,route,Relay.Pair.pull]
  rfl

variable (g : Relay.Gates c h (width h (Grid.width x)+8))

@[noinline] private def localChecks :=
  let eval := (page q x).1
  let host := hostPort (route c h x y)
  let memory := mem c h (Grid.width x)
  let atRow := Proof.Segmented.Gates.columns M
  (fun t (r s : Lane K (M+14)) =>
    g.run 0 t (r ∘ atRow) (s ∘ atRow) ++
      (eval r ++ (halves q host 10 11 r ++ halves q memory 12 13 r)), ())

private theorem zero_eq (t : K) (r s : Lane K (M+14)) :
    (localChecks q x y g).1 t r s =
      (Ports.assemble q (route c h x y) g).run 0 t r s := by
  rw [localChecks]
  dsimp only
  rw [page_eq q x y t r s]
  simp only [Ports.assemble,Air.append,Air.rewire,restrict,Ports.pair_eq,Fin.val_zero,decide_true,
    if_true,check_zero,scan_zero,List.append_nil,halves,side_eq]

@[noinline] def prepare :=
  let localRow := (localChecks q x y g).1
  let other := Ports.assemble q (route c h x y) g
  (fun i : Fin (h+1) => if i = 0 then localRow else other.run i, ())

theorem prepare_eq : (prepare q x y g).1 = (Ports.assemble q (route c h x y) g).run := by
  funext i
  by_cases e : i = 0
  · subst i
    simp only [prepare,if_true]
    exact funext fun t => funext fun r => funext (zero_eq q x y g t r)
  · simp only [prepare,e,if_false]

end Uxn.ZK.Transparent.PageMarker

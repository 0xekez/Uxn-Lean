import ZKVM.Proof.Segmented.Gates.Selectors
import ZKVM.Transparent.OctetProduct

/-! All six public port checks use one challenge. Share one multiplier
table between every row, port and translation of a circuit. -/
namespace Uxn.ZK.Transparent.Ports
open Proof.Universal Proof.Universal.Geometry Proof.Universal.AdjacentAir
open Proof.Universal.Cpu.Air Proof.Universal.Relay
open Proof.Universal.AdjacentAir.Peripherals
open private Proof.Segmented.Gates.core Proof.Segmented.Gates.columns
  Proof.Segmented.Gates.bundle Proof.Segmented.Gates.constraints
  Proof.Segmented.Gates.optimize Proof.Segmented.Gates.optimize_eq
  Proof.Segmented.Gates.accelerated_constraints Proof.Segmented.Gates.sparse_constraints
  from ZKVM.Proof.Segmented.Gates.Selectors

variable {c h k l u w : Nat} {x : PublicInput} {v : Core c h k x}
  {z : Scalar c h} (plan : Evaluation z)

private def replace {K : Type} [Field K] {d a : Nat}
    (b : Block K k d a) (f : K → Lane K k → List K) (same : f = b.run) : Block K k d a where
  run := f
  count := b.count
  bounded := by rw [same]; exact b.bounded
  degree := by rw [same]; exact b.degree

private theorem replace_eq {K : Type} [Field K] {d a : Nat}
    (b : Block K k d a) (f : K → Lane K k → List K) (same : f = b.run) :
    replace b f same = b := by subst f; rfl

private def marker (p : Port (Scalar c h) k l) (i : Fin 14) :=
  replace (pin p z i) (fun _ r =>
    [r (aux k i) - plan.run (List.ofFn (p.run (r ∘ front k)))]) (by
      funext _ r
      simp only [Evaluation.correct,pin,digest]
    )

private theorem marker_eq (p : Port (Scalar c h) k l) (i : Fin 14) :
    marker plan p i = pin p z i := replace_eq ..

private def pair (p : Relay.Pair c h k l) (a b : Fin 14) (page : Bool) :=
  let e := {edge p z a b with
    body := (marker plan p.input a).append (marker plan p.output b)}
  restrict e.air (routeAt page)

private theorem pair_eq (p : Relay.Pair c h k l) (a b : Fin 14) (page : Bool) :
    pair plan p a b page = check p z a b page := by
  simp only [pair,marker_eq,Relay.check,edge]

private def assemble (p : Routing v u w) (g : Relay.Gates c h (width h k+8)) :=
  ((restrict g (fun i => decide (i.val = 0))).rewire (Proof.Segmented.Gates.columns _)).append <|
  (pair plan (pagePort p) 8 9 true).append <|
  (pair plan (hostPort p) 10 11 false).append <|
  (pair plan (mem c h k) 12 13 false).append (scan (scans c h) (width h k)).air

variable (n : Nat) (input : PublicInput) (y : PublicOutput)

private def circuit (cached : Bool) (a : Scalar (uxn.cap n input y) (Limits.depth n input)) :=
  let c := uxn.cap n input y
  let h := Limits.depth n input
  assemble (OctetProduct.prepare a) (Relay.route c h input y)
    (if cached then Proof.Segmented.Gates.Boot.peripherals (Proof.Segmented.Gates.core c h input y) y a
     else Peripherals.layout (Proof.Segmented.Gates.core c h input y) y a)

private theorem circuit_eq (cached : Bool) :
    circuit n input y cached = Proof.Segmented.Gates.constraints n input y cached := by
  funext a
  simp only [circuit,assemble,pair_eq,Proof.Segmented.Gates.constraints,Proof.Segmented.Gates.bundle]

def accelerated :=
  Proof.Segmented.Gates.optimize (uxn.accelerated n input y) (circuit n input y true)
    ((circuit_eq ..).trans (Proof.Segmented.Gates.accelerated_constraints ..))

theorem accelerated_eq : accelerated n input y = uxn.accelerated n input y :=
  Proof.Segmented.Gates.optimize_eq ..

end Uxn.ZK.Transparent.Ports

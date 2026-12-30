import ZKVM.Transparent.PageSummary

/-! Select a cached CPU page and controller state once per row.
The two page links share a lookup of the common weighted CPU body. -/
namespace Uxn.ZK.Transparent.PagePins
open Proof.Universal Proof.Universal.Geometry Proof.Universal.Controller
open Proof.Universal.Cpu Proof.Universal.Cpu.Air Proof.Universal.AdjacentAir
open Proof.Universal.AdjacentAir.Peripherals
open private Weights.summary Weights.summary_eq from ZKVM.Transparent.Weights
open private Controller.CacheTable.number from ZKVM.Proof.Universal.CacheTable

variable {c h : Nat} (x : PublicInput) (p : CacheTable.Pages (Scalar c h) x.logSteps)
  (b : Before c h (Grid.width x)) (rows : b ∘ coreWire h (Grid.width x) = CacheTable.rows x p)
  (z : Scalar c h)

private def cpu (a : Row h) :=
  let i := Controller.CacheTable.number a
  (p.atTick (tick x i)).cpu (Slots.slot i)

private def full (a : Row h) :=
  let i := Controller.CacheTable.number a
  let v := p.atTick (tick x i)
  Fin.append (v.cpu (Slots.slot i)) (v.controller (enabled x i))

include rows in
private theorem line (a : Row h) :
    Relay.line b a ∘ coreWire h (Grid.width x) = full x p a := by
  funext j
  change (b ∘ coreWire h (Grid.width x)) j a = _
  rw [rows]
  cases j using Fin.addCases with
  | left i => simp only [CacheTable.rows,Grid.matrix,full,Fin.append_left]
  | right i => simp only [CacheTable.rows,Grid.matrix,full,Fin.append_right]

include rows in
private theorem page (a : Row h) :
    (Relay.line b a ∘ coreWire h (Grid.width x)) ∘ Grid.first x = cpu x p a := by
  rw [line x p b rows]
  funext j
  simp only [Function.comp_apply,Grid.first,full,Fin.append_left,cpu]

structure Cache (K : Type) where
  plan : PageSummary.Plan K
  base : PageSummary.Index K
  controller : List K
  memory : List K

@[noinline] def prepare : Cache (Scalar c h) :=
  let q := PageSummary.prepare z
  ⟨q,PageSummary.index p q.body,PageSummary.powers z 1 (Link.width x.logSteps),
    PageSummary.powers z 1 (33+h)⟩

private def score (q : Cache (Scalar c h)) (u : PageSummary.Part c h 96)
    (w : PageSummary.Part c h 43) (a : Row h) :=
  let i := Controller.CacheTable.number a
  let j := tick x i
  PageSummary.apply q.plan u w (p.atTick j) (q.base.read j) (Slots.slot i)

private theorem score_eq (u : PageSummary.Part c h 96) (w : PageSummary.Part c h 43) (a : Row h) :
    score x p (prepare x p z) u w a =
      Relay.digest ((u.append (PageSummary.mainPort c h)).append w) z (cpu x p a) := by
  simp only [score,prepare,PageSummary.read_eq,PageSummary.apply_eq,cpu]

private def host (ws : List (Scalar c h))
    (port : Port (Scalar c h) (Grid.width x) (Link.width x.logSteps)) (a : Row h) :=
  PageSummary.dot ws (port.run (full x p a))

variable (y : PublicOutput)

/-- Keep the port construction outside both arguments of the matrix.
The pair is forced when the challenge is supplied. -/
@[noinline] def pins (q : Cache (Scalar c h)) : Matrix c h 6 × Unit :=
  let first := PageSummary.product c h
  let last := PageSummary.signals c h
  let ports := (Relay.route c h x y).host
  let memory := Relay.mem c h (Grid.width x)
  (![score x p q first.input last.input,score x p q first.output last.output,
    host x p q.controller ports.input,host x p q.controller ports.output,
    Weights.summary memory.input b q.memory,Weights.summary memory.output b q.memory], ())

include rows in
theorem pins_eq :
    (pins x p b y (prepare x p z)).1 = Relay.pins (Relay.route c h x y) z b := by
  have a : score x p (prepare x p z) (PageSummary.product c h).input (PageSummary.signals c h).input =
      Relay.summary (Relay.pagePort (Relay.route c h x y)).input z b := by
    funext i
    rw [score_eq]
    change _ = Relay.digest (PageUnit.kernel c h).input z
      ((Relay.line b i ∘ coreWire h (Grid.width x)) ∘ Grid.first x)
    rw [page x p b rows]
    rfl
  have r : score x p (prepare x p z) (PageSummary.product c h).output (PageSummary.signals c h).output =
      Relay.summary (Relay.pagePort (Relay.route c h x y)).output z b := by
    funext i
    rw [score_eq]
    change _ = Relay.digest (PageUnit.kernel c h).output z
      ((Relay.line b i ∘ coreWire h (Grid.width x)) ∘ Grid.first x)
    rw [page x p b rows]
    rfl
  have next (u : Port (Scalar c h) (Grid.width x) (Link.width x.logSteps)) :
      host x p (prepare x p z).controller u =
        fun i => Relay.digest u z (Relay.line b i ∘ coreWire h (Grid.width x)) := by
    funext i
    rw [line x p b rows,Relay.digest_eq]
    simp only [host,prepare,PageSummary.dot_eq,one_mul,Relay.sumAt]
  have mem (u : Port (Scalar c h) (width h (Grid.width x)) (33+h)) :
      Weights.summary u b (prepare x p z).memory = Relay.summary u z b :=
    Weights.summary_eq u b z
  have pull (q : Relay.Pair c h (Grid.width x) (Link.width x.logSteps)) :
      Relay.summary (q.pull (coreWire h (Grid.width x))).input z b =
          host x p (prepare x p z).controller q.input ∧
      Relay.summary (q.pull (coreWire h (Grid.width x))).output z b =
          host x p (prepare x p z).controller q.output := by
    rw [next,next]
    constructor <;> funext i <;>
      simp only [Relay.summary,Relay.digest_eq,Relay.sumAt,Relay.Pair.pull]
  have step := pull (Relay.route c h x y).host
  simp only [pins,a,r,mem,Relay.pins,Relay.hostPort,step.1,step.2]

end Uxn.ZK.Transparent.PagePins

import ZKVM.Transparent.PagePins

/-! Reuse the instruction table that already serves the UXN private
columns when deriving the challenge-dependent page and host links. -/
namespace Uxn.ZK.Transparent.PageWitness
open Proof.Universal Proof.Universal.Geometry Proof.Universal.Controller
open Proof.Universal.AdjacentAir Proof.Universal.AdjacentAir.Peripherals

variable {c h : Nat} (x : PublicInput) (y : PublicOutput) (rs : List Sample)

private def extend (p : CacheTable.Pages (Scalar c h) x.logSteps)
    (t : Circuit.Witness c h (width h (Grid.width x)) 8) : Circuit.Witness c h (width h (Grid.width x)) 14 :=
  ⟨t.before,Memory.Prepared.stage
    (fun z => (t.after z,PagePins.pins x p t.before y (PagePins.prepare x p z)))
    (fun q => Fin.append q.1 q.2.1)⟩

private theorem extend_eq (p : CacheTable.Pages (Scalar c h) x.logSteps)
    (t : Circuit.Witness c h (width h (Grid.width x)) 8)
    (rows : t.before ∘ coreWire h (Grid.width x) = CacheTable.rows x p) :
    extend x y p t = Relay.extend (Relay.route c h x y) t := by
  unfold extend Relay.extend
  congr 1
  funext z
  simp only [Memory.Prepared.stage, PagePins.pins_eq x p t.before rows]

@[noinline] private def prepare (c h : Nat) :
    Circuit.Witness c h (width h (Grid.width x)) 14 :=
  let dir := CacheTable.directory x.args
  let ts := CacheTable.frames x (CacheTable.lookup dir) rs
  let pages := CacheTable.collect c h x (CacheTable.lookup dir) ts
  extend x y pages (Peripherals.witness x rs
    ⟨CacheTable.rows x pages,
      List.ofFn (scatter x h fun i => ts[i]?.bind (CacheTable.request (CacheTable.lookup dir))),
      scatter x h fun i => ts[i]?.bind Console.Tick.event⟩)

private theorem prepare_eq (c h : Nat) :
    prepare x y rs c h = Relay.extend (Relay.route c h x y)
      (Peripherals.witness x rs (Controller.source c h x rs)) := by
  rw [Controller.indexed_eq]
  unfold prepare Controller.indexed
  dsimp only
  apply extend_eq
  simp only [Peripherals.witness,Peripherals.join,core_base]

variable (n : Nat) (t : Trace)

def assignment : (uxn.instanceAt n x y).Witness :=
  prepare x y t.rows (uxn.cap n x y) (Limits.depth n x)

theorem assignment_eq : assignment x y n t = uxn.assignment n x y t := prepare_eq ..

end Uxn.ZK.Transparent.PageWitness

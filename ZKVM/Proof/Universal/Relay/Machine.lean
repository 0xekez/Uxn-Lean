import ZKVM.Proof.Universal.Relay.Read
import ZKVM.Proof.Universal.ProcessorGates
import ZKVM.Proof.Universal.GateMachine.ControllerPorts
import ZKVM.Proof.Universal.GateMachine.Peripherals

/-! The shifted reads address only port bundles. Packet offsets need the
public height and the width of the core, and the two host port offsets
need only the clock width. -/
namespace Uxn.ZK.Proof.Universal.GateMachine
open Compute Arithmetic Geometry AdjacentAir Controller
open AdjacentAir.Peripherals (memWire memAux argAux writeAux)
variable {I : Type} {u : Env I} {c h k : I → Nat} {x : I → PublicInput} {y : I → PublicOutput}
    {j : (i : I) → Fin (h i+1)} {t : (i : I) → Scalar (c i) (h i)}

private theorem readPage {p : Site u c h j t}
    (a : (i : I) → Slots.Kernel (c i) (h i) Cpu.PageUnit.width 1744)
    (proc : Staged p a) (x : I → PublicInput) :
    ReadPair u (fun i => (Relay.Pair.mk (a i).input (a i).output).pull (Grid.first (x i))) := by
  have get (r : Rows c h (fun i => Grid.width (x i))) (data : Read u c h r) :
      Read u c h (fun i => r i ∘ Grid.first (x i)) :=
    Vec.left data p.ready.width (.const _ Cpu.PageUnit.width)
  exact ⟨fun r data => proc.input (fun i => r i ∘ Grid.first (x i)) (get r data),
    fun r data => proc.output (fun i => r i ∘ Grid.first (x i)) (get r data)⟩

open Cpu.PageUnit in
theorem pagePair (p : Site u c h j t) (_steps : Count u (fun i => (x i).logSteps)) :
    ReadPair u (fun i => (Relay.route (c i) (h i) (x i) (y i)).page) := by
  exact readPage (fun i => kernel (c i) (h i))
    ((repeated p cpuCols).join (router p row.slots ctrl aux slot)) x

theorem hostPair (p : Site u c h j t) (steps : Count u (fun i => (x i).logSteps)) :
    ReadPair u (fun i => (Relay.route (c i) (h i) (x i) (y i)).host) :=
  ⟨fun _ data => ControllerPorts.input (x := x) p.ready.width steps data,
   fun _ data => ControllerPorts.output (x := x) p.ready.width steps data⟩

theorem memPair (p : Site u c h j t) (cols : Count u k) :
    ReadPair u (fun i => Relay.mem (c i) (h i) (k i)) := by
  have w := p.ready.width
  have words := (Count.const u 33).add p.height
  have start := (Count.const u 42).add words
  have range := words.add (.const _ 18)
  have stop := start.add (range.add ((Count.const _ 18).add p.height.succ))
  constructor
  · intro r data
    have mem := Vec.left (Vec.right data w cols) w (memWidth p.height)
    refine (Vec.right mem w stop).eq fun i => ?_
    refine congrArg List.ofFn ?_
    exact congrArg (fun g => r i ∘ memWire (h i) (k i) ∘ g)
      ((Memory.packet _ (h i)).symm_apply_apply _).symm
  · intro r data
    have mem := Vec.left (Vec.right data w cols) w (memWidth p.height)
    have sorted := Vec.right (Vec.left mem w stop) w start
    refine (Vec.left (Vec.left sorted w range) w words).eq fun i => ?_
    refine congrArg List.ofFn ?_
    exact congrArg (fun g => r i ∘ memWire (h i) (k i) ∘ g)
      ((Memory.packet _ (h i)).symm_apply_apply _).symm

theorem scanPair (p : Site u c h j t) :
    ReadPair u (fun i => Relay.scans (c i) (h i)) := by
  constructor
  · intro r data
    exact append_ports (picks p data (memAux ∘ Fin.castAdd 2))
      (append_ports (picks p data (fun _ : Fin 1 => argAux 0))
        (picks p data (fun _ : Fin 1 => writeAux 0)))
  · intro r data
    exact append_ports (picks p data (memAux ∘ (Fin.natAdd 2 : Fin 2 → Fin 4)))
      (append_ports (picks p data (fun _ : Fin 1 => argAux 1))
        (picks p data (fun _ : Fin 1 => writeAux 1)))

end Uxn.ZK.Proof.Universal.GateMachine

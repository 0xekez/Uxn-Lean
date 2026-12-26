import ZKVM.Proof.Universal.AdjacentAir.Peripherals.Binding
import ZKVM.Proof.Universal.AdjacentAir.Peripherals.Witness

namespace Uxn.ZK.Proof.Universal.Relay
open Cpu.Air AdjacentAir Geometry Peripherals
variable {c h k l : Nat} {x : PublicInput}

structure Pair (c h k l : Nat) where
  input : Port (Scalar c h) k l
  output : Port (Scalar c h) k l

def Pair.Links (p : Pair c h k l) (g : Scalar c h) (r s : Lane (Scalar c h) k) :=
  ∀ j, g * (p.output.run r j - p.input.run s j) = 0

structure Routing (v : Core c h k x) (u w : Nat) where
  page : Pair c h k u
  host : Pair c h k w
  localZero : ∀ t r s s', v.layout.run 0 t r s = v.layout.run 0 t r s'
  spec : ∀ i t r s, Vanish (v.layout.run (Fin.succ i) t r s) ↔
    ((i.val < 4 → page.Links (Adjacent.carry c i t) r s) ∧
      host.Links (Adjacent.carry c i t) r s)

def Pair.pull {d : Nat} (p : Pair c h k l) (f : Fin k → Fin d) : Pair c h d l where
  input := ⟨fun r => p.input.run (r ∘ f),fun n q hq => p.input.degree n (q ∘ f) (fun j => hq (f j))⟩
  output := ⟨fun r => p.output.run (r ∘ f),fun n q hq => p.output.degree n (q ∘ f) (fun j => hq (f j))⟩

end Uxn.ZK.Proof.Universal.Relay

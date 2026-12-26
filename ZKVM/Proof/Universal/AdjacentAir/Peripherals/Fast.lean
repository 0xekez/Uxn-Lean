import ZKVM.Proof.Universal.AdjacentAir.Peripherals.Binding
import ZKVM.Proof.Universal.AdjacentAir.Peripherals.Witness
import ZKVM.Proof.Universal.AdjacentAir.BootSlots.Fast

/-! Pointwise-identical public polynomial evaluation for the prover.
The verifier stays on the sparse layout and constructs no table. -/
namespace Uxn.ZK.Proof.Universal.AdjacentAir.Peripherals
open Geometry Cpu.Air
variable {c h k : Nat} {x : PublicInput}
variable (v : Core c h k x) (y : PublicOutput) (z : Scalar c h)

def fastLayout : Air (grid c (Adjacent.slots h)) (Fin (width h k+8)) :=
  (v.layout.rewire (Fin.castAdd 8 ∘ coreWire h k)).append <|
  ((bridge v).air.rewire (Fin.castAdd 8)).append <|
  ((Memory.layout c h z).air.rewire (extend (memWire h k) memAux)).append <|
  ((BootSlots.fastLayout c h x (Memory.columns h).slot).air.rewire (extend (memWire h k) memAux)).append <|
  ((ArgumentSlots.layout c h x z).air.rewire (extend (argWire h k) argAux)).append <|
  (Writes.layout (Writes.lift 2 v.writes) (Writes.appended c h k) z y.writes).air.rewire
    (extend (coreWire h k) writeAux)

theorem fastLayout_eq : fastLayout v y z = layout v y z := by
  rw [fastLayout,BootSlots.fastLayout_eq]
  rfl

end Uxn.ZK.Proof.Universal.AdjacentAir.Peripherals

import ZKVM.Proof.Universal.Cpu.PortBlock
import ZKVM.Proof.Universal.AdjacentAir.Slots.Stream

namespace Uxn.ZK.Proof.Universal.Cpu.Stream

/-- Compute the two factors directly, without reconstructing previous
subrows or performing field arithmetic in witness generation. -/
def factors (r : Regs) (b : Window) : Word × Word :=
  let v := inputs r b
  let p := chosen b
  let a := v.word 0 0 p.a
  let y := v.word 0 0 p.b
  (a,if (Wires.tag b).division then y/a else y)

end Uxn.ZK.Proof.Universal.Cpu.Stream

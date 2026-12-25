import ProgramProofs.Host.Reduction
import ProgramProofs.Host.IO
import ProgramProofs.Uxnmin.Rom

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace ProgramProofs.Uxnmin
open Uxn Uxn.Host ProgramProofs.Host

/-- A supported device write either emits a console byte or advances silently. -/
def deviceOutput (port value : Byte) (next : α) : Action α :=
  if port = Port.Console.write then .output (.stdout (UInt8.ofBitVec value)) next
  else if port = Port.Console.error then .output (.stderr (UInt8.ofBitVec value)) next
  else .step next

def deviceHost (host : Uxn.Host.State) (port value : Byte) : Uxn.Host.State :=
  if port = Port.Console.vectorLow then
    { host.write port value with consoleVector := (host.write port value).read Port.Console.vector ++ value }
  else host.write port value

/-- Outside the file devices, the host emits at most one byte and never patches RAM. -/
theorem deo_nonfile (memory : Uxn.Memory) (host : Uxn.Host.State) (port value : Byte)
    (supported : port ∉ Port.File.ports) (k : Patch → Uxn.Host.State → α) :
    host.deo memory port value k = deviceOutput port value (k {} (deviceHost host port value)) := by
  change ¬(0xa0#8 ≤ port ∧ port < 0xc0#8) at supported
  simp only [Uxn.Host.State.deo]
  split <;> simp_all [deviceOutput, deviceHost, uxn_state, Uxn.Host.State.readWord,
    Uxn.Host.State.read, Uxn.Host.State.write, Vector.get, Fin.cast, Array.getElem_set]
  rfl

end ProgramProofs.Uxnmin

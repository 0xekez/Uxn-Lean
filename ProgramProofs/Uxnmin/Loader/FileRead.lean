import ProgramProofs.Uxnmin.Rom
import ProgramProofs.Host.Reduction
import ProgramProofs.Host.IO

set_option linter.unusedSimpArgs false
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open private Uxn.Host.fileName Uxn.Host.File.read from Uxn.Host

namespace ProgramProofs.Uxnmin
open Uxn Uxn.Host ProgramProofs.Host

/-- Opening the latched name and reading it produces the same bytes as the loader. -/
theorem file_read_success (mem : Memory) (filename : String) (program : ByteArray)
    (f : File) (before after : Void IO.RealWorld)
    (name : f.name = some 0) (handle : f.handle = none)
    (decode : Uxn.Host.fileName mem 0 = some filename)
    (read : (do (← File.Handle.open filename).read (ramSize - 0x100).toUSize) before =
      .ok program after) :
    ∃ h, f.read mem (ramSize - 0x100).toUSize before = .ok (some (h, program)) after := by
  cases opened : File.Handle.open filename before with
  | error error world => simp [io_bind_apply, opened] at read
  | ok file world =>
    refine ⟨file, ?_⟩
    simp [io_bind_apply, opened] at read
    simp only [BitVec.ofNat_eq_ofNat] at decode
    simp [Uxn.Host.File.read, handle, name, decode, io_catch, io_bind_apply, opened, read,
      EarlyReturnT.return, EarlyReturn.runK, ExceptT.pure, ExceptT.bind, ExceptT.lift,
      ExceptT.mk, ExceptT.run]
    rfl

end ProgramProofs.Uxnmin

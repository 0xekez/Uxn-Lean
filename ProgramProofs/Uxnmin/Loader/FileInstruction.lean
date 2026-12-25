import ProgramProofs.Uxnmin.Steps
import ProgramProofs.Uxnmin.Loader.FileRead

set_option linter.unusedSimpArgs false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open private Uxn.Host.fileName Uxn.Host.State.readFile Uxn.Host.File.read from Uxn.Host
namespace ProgramProofs.Uxnmin.Model
open Uxn Uxn.Host ProgramProofs.Host

/-- The file-device instruction performs the same successful open/read as direct loading. -/
theorem loader_file (host : Uxn.Host.State) (filename : String) (program : ByteArray)
    (before after : Void IO.RealWorld)
    (control : host.control = .evaluating (.console .input))
    (pc : host.vm.pc = 0x135) (instruction : host.vm.mem.ram 0x135 = 0x37)
    (working : host.vm.mem.wstk.ptr = 3)
    (high : host.vm.mem.wstk.data 0 = 0x09) (low : host.vm.mem.wstk.data 1 = 0x59)
    (port : host.vm.mem.wstk.data 2 = 0xac)
    (name : host.file.name = some 0) (length : host.file.length = 0xf6a7)
    (handle : host.file.handle = none)
    (decode : Uxn.Host.fileName host.vm.mem 0 = some filename)
    (read : (do (← File.Handle.open filename).read (ramSize - 0x100).toUSize) before = .ok program after) :
    ∃ final : Uxn.Host.State,
      Configuration.next (.running host before) = some (.running final after) ∧
      final.control = .evaluating (.console .input) ∧ final.read 0x0f = host.read 0x0f ∧
      final.consoleVector = host.consoleVector ∧
      final.vm = ({ramWrites := program.data.toList.zipIdx.map fun (byte, i) =>
        (0x959 + BitVec.ofNat 16 i, byte.toBitVec)} : Patch).apply
          {host.vm with pc := 0x136, mem.wstk.ptr := 0} := by
  simp only [BitVec.ofNat_eq_ofNat] at pc instruction working high low port
  have read_eq (state : Uxn.Host.State) (port : Byte) : state.read port = state.ports[port.toNat] := rfl
  let vm : Uxn.State := {host.vm with pc := 0x136, mem.wstk.ptr := 0}
  let prepared := (host.write 0xac 0x09).write 0xad 0x59
  have hostStep : Uxn.Host.step host.vm host =
      prepared.readFile vm.mem (fun patch t => (.next (patch.apply vm), t)) := by
    simp [Uxn.Host.step, uxn_state, uxn_step, pc, instruction, working, high, low, port,
      Uxn.Host.State.respond, Request.Result, vm, prepared]
    rfl
  have destination : prepared.readWord Port.File.read = 0x0959 := by
    simp [prepared, Uxn.Host.State.readWord, read_eq, Uxn.Host.State.write, Port.File.read, Vector.getElem_set]
  obtain ⟨h, loaded⟩ := file_read_success vm.mem filename program prepared.file before after name handle decode read
  have limit : (min prepared.file.length.toNat (0x10000 - (0x959#16).toNat)).toUSize =
      (ramSize - 0x100).toUSize := by
    change (min host.file.length.toNat _).toUSize = _
    rw [length]
    rfl
  simp only [Configuration.next, Uxn.Host.State.next, control, hostStep, Uxn.Host.State.readFile,
    destination, BitVec.ofNat_eq_ofNat, limit, Action.map, Option.map_some, Action.run,
    io_bind_apply, loaded]
  refine ⟨_, rfl, control, ?_, rfl, rfl⟩
  simp [Uxn.Host.State.resume, prepared, Uxn.Host.State.writeWord, Uxn.Host.State.write,
    read_eq, Port.File.success, Vector.getElem_set]

end ProgramProofs.Uxnmin.Model

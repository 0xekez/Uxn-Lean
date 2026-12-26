import ZKVM.Proof.Universal.ControllerShrink

/-! The controller witness commutes with bit lifting from the base
field. In particular, one fixed record suffices for all extension
degrees used by the prover. -/
namespace Uxn.ZK.Proof.Universal.Controller.Compact
open Cpu.Air Cpu.PageUnit Proximity Cpu.WitnessBits AdjacentAir
variable (f : Binary) {d : Nat}

private theorem zeroes : embed f ∘ zeros d = zeros d := funext fun _ => zero f

private theorem map_work (m : Console.Resume) :
    (Work.encode B d m).map (embed f) = Work.encode f.K d m := by
  cases m <;> simp only [Work.encode,Work.map,Work.argument,Work.input,Work.finish,
    zero,one,zeroes,lane]

private theorem map_phase (m : Console.Mode) :
    (Phase.encode B d m).map (embed f) = Phase.encode f.K d m := by
  cases m <;> simp only [Phase.encode,Phase.running,Phase.emit,Phase.polling,Phase.map,
    map_work,zero,one,zeroes,lane]
  simp only [Phase.start,Work.finish,Work.map,zero,one,zeroes]

private theorem map_link (s : Status) :
    (Link.encode B d s).map (embed f) = Link.encode f.K d s := by
  rcases s with _|⟨⟨r,m⟩,e⟩
  · have z : (Cpu.Registers.layout (zeros 81)).map (embed f) =
        Cpu.Registers.layout (zeros 81) := by
      apply Cpu.Registers.layout.symm.injective
      rw [map_registers,Equiv.symm_apply_apply,Equiv.symm_apply_apply,zeroes]
    simp only [Link.encode,Link.ended,Link.map,z,Phase.idle,Phase.map,Work.finish,
      Work.map,zero,one,zeroes]
  · simp only [Link.encode,Link.map,map_phase,registers,flag]

private theorem map_write (x : Cpu.Retirement B) :
    embed f ∘ Writes.fromCpu x = Writes.fromCpu (x.map (embed f)) := by
  funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ j => cases j using Fin.cases <;> rfl

private theorem map_destination (u : Context B d) (noArgs : Bool) (arm : Arm) :
    (u.destination noArgs arm).map (embed f) =
      (u.map (embed f)).destination noArgs arm := by
  have z : (Link.ended (R := B) (d := d)).map (embed f) = Link.ended :=
    map_link f none
  cases arm <;> simp only [Context.destination,Context.retired,silent,Context.send,
    Context.ending,Result.map,z,map_write,Context.map,Cpu.Row.map,zeroes,zero,one]
  all_goals try rfl
  all_goals
    try split
  all_goals
    simp only [Link.map,Phase.map,Phase.polling,Phase.emit,Work.map,Work.input,
      Work.finish,Work.argument,Delta.map,Cpu.Registers.map,lane,zero,one,zeroes] <;> try rfl

private theorem map_typed (en : Bool) (s : Status) (a : Data) (b : Console.Cell) :
    (typed B d en s a b).map (embed f) = typed f.K d en s a b := by
  simp only [typed,Context.map,Delta.map,flag,map_link,Cpu.WitnessBits.row,Data.signals,
    signals,lane]

theorem map_model (noArgs en : Bool) (s : Status) (a : Data) (b : Console.Cell)
    (arm : Arm) :
    (model Binary.base d noArgs en s a b arm).map (embed f) =
      model f d noArgs en s a b arm := by
  have wt (j : Fin 17) : embed f ∘ Guard.pick j = Guard.pick j := by
    funext i
    simp only [Guard.pick,Function.comp_apply,apply_ite (embed f),zero,one]
  simp only [model,HostCols.honest,HostCols.map,HostCols.adviceFor,Advice.honest,
    Advice.map,carry,test,flag,wt,map_destination,map_typed,map_link,lane]

def small (x : PublicInput) (u : Frame) (en : Bool) : HostCols B 0 :=
  model Binary.base 0 x.args.isEmpty en (before u) (device u) (byte x u) (choice x u en)

theorem strip_fill (c h : Nat) (x : PublicInput) (u : Frame) (en : Bool) :
    strip (fill c h x u en) = (small x u en).map (embed (Geometry.FieldAt c h)) := by
  rw [small,map_model]
  exact smaller ..

end Uxn.ZK.Proof.Universal.Controller.Compact

import ZKVM.Proof.Universal.ControllerBlock

namespace Uxn.ZK.Proof.Universal.Controller
open Cpu Cpu.Air Cpu.PageUnit Cpu.SlotRouter Proximity
variable {K : Type} [Field K] {d : Nat}

theorem work_inputs (k : Console.Resume) :
    (Work.encode K d k).index = bits K (BitVec.ofNat d (cursors k).1) ∧
    (Work.encode K d k).offset = bits K (BitVec.ofNat d (cursors k).2) := by
  cases k with
  | arg => exact ⟨rfl,rfl⟩
  | _ => exact ⟨bits_zero.symm,bits_zero.symm⟩

theorem link_inputs (s : Status) :
    (Link.encode K d s).phase.work.index = bits K (BitVec.ofNat d (pointer s).1) ∧
    (Link.encode K d s).phase.work.offset = bits K (BitVec.ofNat d (pointer s).2) ∧
    (Link.encode K d s).regs.vector = bits K (vector s) := by
  rcases s with _|⟨⟨r,m⟩,e⟩
  · exact ⟨bits_zero.symm,bits_zero.symm,bits_zero.symm⟩
  · cases m with
    | reset => exact ⟨bits_zero.symm,bits_zero.symm,rfl⟩
    | eval k | deliver _ _ k | poll k => exact ⟨(work_inputs k).1,(work_inputs k).2,rfl⟩

theorem signal_status (a : Data) : (a.signals K).status = bits K (status a) := by
  simp only [Data.signals,Signals.encode,Signals.payload,status]
  cases a.mode <;> first | rfl | exact bits_zero.symm

namespace HostCols

variable (f : Binary) (en : Bool) (s : Status) (a : Data) (b : Console.Cell)

def adviceFor (d : Nat) : Advice f.K d :=
  Advice.honest f (BitVec.ofNat d (pointer s).1) (BitVec.ofNat d (pointer s).2)
    (vector s) a.retire.state.vector (status a) b.value.toBitVec

theorem inputs {w : HostCols f.K d} {cpu : Row f.K} {ctrl : Signals f.K}
    (hs : w.now = Link.encode f.K d s) (ha : cpu = Row.encode f.K a.regs a.accesses a.retire)
    (hc : ctrl = a.signals f.K) (hp : w.payload = bits f.K b.value.toBitVec) :
    w.adviceChecks cpu ctrl =
    Advice.residuals (bits f.K (BitVec.ofNat d (pointer s).1))
      (bits f.K (BitVec.ofNat d (pointer s).2)) (bits f.K (vector s))
      (bits f.K a.retire.state.vector) (bits f.K (status a)) (bits f.K b.value.toBitVec)
      w.advice := by
  obtain ⟨i,j,v⟩ := link_inputs (K := f.K) (d := d) s
  rw [adviceChecks,hs,ha,hc,hp,i,j,v,signal_status,Row.encode,state_encode]
  rfl

theorem advice_iff {w : HostCols f.K d} {cpu : Row f.K} {ctrl : Signals f.K}
    (hs : w.now = Link.encode f.K d s) (ha : cpu = Row.encode f.K a.regs a.accesses a.retire)
    (hc : ctrl = a.signals f.K) (hp : w.payload = bits f.K b.value.toBitVec) :
    Vanish (w.adviceChecks cpu ctrl) ↔ w.advice = adviceFor f s a b d := by
  rw [inputs f s a b hs ha hc hp,Advice.correct]
  rfl

theorem context_eq {w : HostCols f.K d} {cpu : Row f.K} {ctrl : Signals f.K}
    (he : w.enabled = liftBit en) (hs : w.now = Link.encode f.K d s)
    (ha : cpu = Row.encode f.K a.regs a.accesses a.retire) (hc : ctrl = a.signals f.K)
    (hp : w.payload = bits f.K b.value.toBitVec) (hf : w.final = liftBit b.final)
    (h : Vanish (w.adviceChecks cpu ctrl)) :
    w.context cpu ctrl = typed f.K d en s a b := by
  rw [inputs f s a b hs ha hc hp] at h
  obtain ⟨i,j,u,v,x,y⟩ := Advice.results f _ _ _ _ _ _ _ h
  obtain ⟨r,t,_⟩ := link_inputs (K := f.K) (d := d) s
  rw [context,he,hs,ha,hc,hp,hf,delta,hs,r,t,u,v,x,y]
  unfold typed
  exact congrArg (fun z => Context.mk (liftBit en) (Link.encode f.K d s) _ _ _ _ z)
    (congrArg₂ (fun a b => Delta.mk a b _ _ _ _) i j)

end HostCols
end Uxn.ZK.Proof.Universal.Controller

import ZKVM.Proof.Universal.ControllerInputs

/-! The controller receives an encoded incoming link and the CPU's
typed row and mode. It recovers a byte and a final-cell bit from its
own checked advice, then forces one of the seventeen transition arms.
The semantic interpretation of those arms is separate. -/
namespace Uxn.ZK.Proof.Universal.Controller.HostCols
open Cpu Cpu.Air Cpu.PageUnit Cpu.SlotRouter Proximity AdjacentAir
variable {d k : Nat}

def honest (f : Binary) (d : Nat) (en : Bool) (s : Status) (a : Data) (b : Console.Cell)
    (out : Result f.K d) (arm : Arm) : HostCols f.K d :=
  ⟨liftBit en,Link.encode f.K d s,bits f.K b.value.toBitVec,liftBit b.final,
    adviceFor f s a b d,Guard.pick (armIndex arm),out⟩

variable (f : Binary) {empty : Bool} {exit : UInt32} {en : Bool} {s : Status} {a : Data}
  {b : Console.Cell} {out : Result f.K d} {arm : Arm}

private theorem flag {x : f.K} (h : x * (x - 1) = 0) : ∃ b, x = liftBit b := by
  rcases mul_eq_zero.mp h with h|h
  · exact ⟨false,h⟩
  · exact ⟨true,sub_eq_zero.mp h⟩

private theorem lifted (v : Bool) :
    liftBit (R := f.K) v * (liftBit v - 1) = 0 := by cases v <;> simp [liftBit]

theorem sound {w : HostCols f.K d} {cpu : Row f.K} {ctrl : Signals f.K}
    (he : w.enabled = liftBit en) (hs : w.now = Link.encode f.K d s)
    (ha : cpu = Row.encode f.K a.regs a.accesses a.retire) (hc : ctrl = a.signals f.K)
    (ok : w.Valid cpu ctrl empty exit) :
    ∃ (b : Console.Cell) (arm : Arm), w.payload = bits f.K b.value.toBitVec ∧
      w.final = liftBit b.final ∧
      Vanish ((typed f.K d en s a b).tests empty exit w.out arm) := by
  obtain ⟨ok,g⟩ := ok
  rw [checks,vanish_append,vanish_append,bitChecks_correct,check_cons] at ok
  obtain ⟨⟨⟨v,hv⟩,hf,_⟩,h⟩ := ok
  obtain ⟨last,hl⟩ := flag f hf
  let cell : Console.Cell := ⟨UInt8.ofBitVec v,last⟩
  have ctx := context_eq f en s a cell he hs ha hc hv hl h
  obtain ⟨i,test⟩ := Guard.selected g
  rw [alternatives,ctx] at test
  exact ⟨cell,arms.get i,hv,hl,test⟩

theorem complete (ok : Vanish ((typed f.K d en s a b).tests empty exit out arm)) :
    (honest f d en s a b out arm).Valid (Row.encode f.K a.regs a.accesses a.retire)
      (a.signals f.K) empty exit := by
  let w := honest f d en s a b out arm
  let cpu := Row.encode f.K a.regs a.accesses a.retire
  let ctrl := a.signals f.K
  have h : Vanish (w.adviceChecks cpu ctrl) := (advice_iff f s a b rfl rfl rfl rfl).mpr rfl
  have ctx := context_eq f en s a b rfl rfl rfl rfl rfl rfl h
  constructor
  · rw [checks,vanish_append,vanish_append,bitChecks_correct,check_cons,
      check_cons]
    exact ⟨⟨⟨_,rfl⟩,lifted f b.final,lifted f en,check_nil⟩,h⟩
  · apply Guard.honest (i := armIndex arm)
    change Vanish ((w.context cpu ctrl).tests empty exit out (arms.get (armIndex arm)))
    rw [armIndex_eq,ctx]
    exact ok

theorem block_sound (w : HostCols (Fin k) d) (cpu : Row (Fin k)) (ctrl : Signals (Fin k))
    {n : Nat} {x : f.K} {r : Lane f.K k} (he : (w.map r).enabled = liftBit en)
    (hs : (w.map r).now = Link.encode f.K d s)
    (ha : cpu.map r = Row.encode f.K a.regs a.accesses a.retire) (hc : ctrl.map r = a.signals f.K)
    (ok : Vanish ((block w cpu ctrl empty exit n).run x r)) :
    ∃ (b : Console.Cell) (arm : Arm), (w.map r).payload = bits f.K b.value.toBitVec ∧
      (w.map r).final = liftBit b.final ∧
      Vanish ((typed f.K d en s a b).tests empty exit (w.map r).out arm) :=
  sound f he hs ha hc ((block_iff w cpu ctrl empty exit n x r).mp ok)

theorem block_complete (w : HostCols (Fin k) d) (cpu : Row (Fin k)) (ctrl : Signals (Fin k))
    (n : Nat) (x : f.K) {r : Lane f.K k}
    (hw : w.map r = honest f d en s a b out arm)
    (ha : cpu.map r = Row.encode f.K a.regs a.accesses a.retire) (hc : ctrl.map r = a.signals f.K)
    (ok : Vanish ((typed f.K d en s a b).tests empty exit out arm)) :
    Vanish ((block w cpu ctrl empty exit n).run x r) := by
  rw [block_iff,hw,ha,hc]
  exact complete f ok

end Uxn.ZK.Proof.Universal.Controller.HostCols

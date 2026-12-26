import ZKVM.Proof.Universal.AdjacentAir.Peripherals.Bridge

/-! Physical order: core, memory base, argument value, memory scans,
argument scan, write digest. Each of the last three components uses
the same challenge. The boot and coupling constraints add no columns. -/
namespace Uxn.ZK.Proof.Universal.AdjacentAir.Peripherals
open Geometry Cpu.Air
variable {c h k : Nat} {x : PublicInput}
variable (v : Core c h k x) (y : PublicOutput) (z : Scalar c h)

def layout : Air (grid c (Adjacent.slots h)) (Fin (width h k+8)) :=
  (v.layout.rewire (Fin.castAdd 8 ∘ coreWire h k)).append <|
  ((bridge v).air.rewire (Fin.castAdd 8)).append <|
  ((Memory.layout c h z).air.rewire (extend (memWire h k) memAux)).append <|
  ((BootSlots.layout c h x (Memory.columns h).slot).air.rewire (extend (memWire h k) memAux)).append <|
  ((ArgumentSlots.layout c h x z).air.rewire (extend (argWire h k) argAux)).append <|
  (Writes.layout (Writes.lift 2 v.writes) (Writes.appended c h k) z y.writes).air.rewire
    (extend (coreWire h k) writeAux)

theorem count : (layout v y z).count = v.layout.count + 236 + 3*h := by
  have bridgeSize : (bridge v).air.count = 36 := rfl
  have writes : (Writes.layout (Writes.lift 2 v.writes)
      (Writes.appended c h k) z y.writes).air.count = 4 := rfl
  simp only [layout,Air.append_count,Air.rewire_count,Memory.count,bridgeSize,
    BootSlots.count,ArgumentSlots.count,writes]
  omega

variable (b : Before c h k) (a : After c h)

structure Parts : Prop where
  core : v.layout.Valid (b ∘ coreWire h k)
  rom : x.rom.size ≤ 0xff00
  copied : Copied v (b ∘ coreWire h k) (b ∘ memWire h k)
  queried : Queried v b
  memory : (Memory.layout c h z).air.Valid
    (Fin.append (b ∘ memWire h k) (a ∘ memAux))
  boot : (BootSlots.layout c h x (Memory.columns h).slot).air.Valid
    (Fin.append (b ∘ memWire h k) (a ∘ memAux))
  arguments : (ArgumentSlots.layout c h x z).air.Valid
    (Fin.append (b ∘ argWire h k) (a ∘ argAux))
  writes : (Writes.layout (Writes.lift 2 v.writes) (Writes.appended c h k) z y.writes).air.Valid
    (Fin.append (b ∘ coreWire h k) (a ∘ writeAux))

theorem valid_iff : (layout v y z).Valid (Fin.append b a) ↔ Parts v y z b a := by
  have base : Fin.append b a ∘ Fin.castAdd 8 = b := funext (Fin.append_left b a)
  have args : (Fin.append b a ∘ extend (argWire h k) argAux : Matrix c h 3) =
      Fin.append (b ∘ argWire h k) (a ∘ argAux) := append_extend b a _ _
  simp only [layout,Air.append_valid,Air.rewire_valid,append_pre,base,append_extend,args,bridge_valid]
  exact ⟨fun ⟨ok,⟨rom,copied,query⟩,mem,boot,args,writes⟩ =>
    ⟨ok,rom,copied,query,mem,boot,args,writes⟩,
    fun p => ⟨p.core,⟨p.rom,p.copied,p.queried⟩,p.memory,p.boot,p.arguments,p.writes⟩⟩

end Uxn.ZK.Proof.Universal.AdjacentAir.Peripherals

import ZKVM.Proof.Universal.AdjacentAir.Peripherals.Layout

/-! The three exceptional sets depend on the first commitment alone.
An accepted assignment outside their union supplies the host semantics,
including the right argument byte at every reported poll. -/
namespace Uxn.ZK.Proof.Universal

/-- At most `d` challenges can violate `P`. When `P z` quantifies over replies,
the same exceptional set must work for every reply. -/
abbrev Outside {K : Type} (d : Nat) (P : K → Prop) :=
  ∃ bad : Finset K, bad.card ≤ d ∧ ∀ z ∉ bad, P z

namespace Outside
variable {K : Type} {d e : Nat} {P Q : K → Prop}

/-- Both checks use the same challenge. No independence is needed. -/
theorem and [DecidableEq K] (hp : Outside d P) (hq : Outside e Q) :
    Outside (d+e) (fun z => P z ∧ Q z) := by
  obtain ⟨s,hs,p⟩ := hp
  obtain ⟨t,ht,q⟩ := hq
  refine ⟨s ∪ t,(Finset.card_union_le ..).trans (Nat.add_le_add hs ht),?_⟩
  intro z fresh
  rw [Finset.mem_union,not_or] at fresh
  exact ⟨p z fresh.1,q z fresh.2⟩

theorem mono (hp : Outside d P) (bound : d ≤ e) (f : ∀ z, P z → Q z) : Outside e Q := by
  obtain ⟨s,hs,p⟩ := hp
  exact ⟨s,hs.trans bound,fun z fresh => f z (p z fresh)⟩

end Outside

namespace AdjacentAir.Peripherals
open Geometry Cpu.Air
variable {c h k : Nat} {x : PublicInput}
variable {v : Core c h k x} {y : PublicOutput} {z : Scalar c h}
    {b : Before c h k} {a : After c h}

theorem Parts.argumentsOK (valid : Parts v y z b a)
    (wide : ArgumentSlots.width x.logSteps ≤ (FieldAt c h).width)
    (safe : (ArgumentSlots.test x (b ∘ argWire h k)).SoundAt z) :
    v.ArgumentsOK (b ∘ coreWire h k) := by
  intro i p reports
  have typed : ArgumentSlots.Reports ((v.args.map (coreWire h k)).map (read b i))
      (some p) := reports
  have claim := (ArgumentSlots.wire_iff _ (argWire h k 0) (read b i) _
    (point c h i) typed).mp (valid.queried i) p rfl
  have packed : ArgumentSlots.value (b ∘ argWire h k) i =
      ArgumentSlots.pack (FieldAt c h) x.logSteps p := claim.2
  have perm := ArgumentSlots.permutation valid.arguments safe
  have member := perm.subset (List.mem_ofFn.mpr ⟨i,packed⟩)
  obtain ⟨q,inside,eq⟩ := List.mem_map.mp member
  rcases List.mem_append.mp inside with first|tail
  · obtain ⟨t,hit,rfl⟩ := List.mem_map.mp first
    have fit : ArgumentSlots.Fits x.logSteps t := Arguments.bounds hit
    exact ArgumentSlots.pack_inj _ wide fit claim.1 eq ▸ hit
  · have none : q = none := (List.mem_replicate.mp tail).2
    subst q
    exact False.elim (ArgumentSlots.pack_ne_zero _ wide p eq.symm)

theorem Parts.front (valid : Parts v y z b a)
    (height : bootClockBits x ≤ h) (ok : v.Sound height y)
    (args : v.ArgumentsOK (b ∘ coreWire h k))
    (writes : v.WritesOK (b ∘ coreWire h k) y) :
    Memory.FrontOK (b ∘ memWire h k) x y := by
  obtain ⟨rs,ticks,fits,slots⟩ := ok _ valid.core args writes
  exact ⟨valid.rom,rs,ticks,fits.2,(BootSlots.linked_iff _ _ height fits).mpr
    ⟨valid.boot,(suffix_iff v valid.copied height rs).mp slots⟩⟩

variable (v : Core c h k x) (y : PublicOutput)
    (height : x.rom.size ≤ 0xff00 → bootClockBits x ≤ h)
    (cells : (Arguments.table x).length ≤ 2^h)
    (memWidth : 33+h ≤ (FieldAt c h).width)
    (argWidth : 2*x.logSteps+10 ≤ (FieldAt c h).width)
    (sound : ∀ rom, v.Sound (height rom) y)

include height cells memWidth argWidth sound in
theorem implication (b : Before c h k) :
    Outside (2^h+2^h+2^h) fun z : Scalar c h =>
      ∀ a : After c h, (layout v y z).Valid (Fin.append b a) → ∃ t, execution.valid x y t := by
  have memory := (Memory.test (b ∘ memWire h k)).exceptions
  have arguments := (ArgumentSlots.test x (b ∘ argWire h k)).exceptions
  rw [Memory.test_size] at memory
  rw [ArgumentSlots.test_size cells] at arguments
  refine ((Outside.and memory arguments).and
    (Writes.fixed v.writes (b ∘ coreWire h k) y.writes (by omega))).mono le_rfl ?_
  rintro z ⟨⟨mem,args⟩,writes⟩ a pass
  have valid := (valid_iff v y z b a).mp pass
  have queried := valid.argumentsOK (by rw [ArgumentSlots.width_eq]; exact argWidth) args
  have ordered : v.WritesOK (b ∘ coreWire h k) y :=
    fun events link => writes _ _ events link valid.writes
  have front := valid.front (height valid.rom) (sound valid.rom) queried ordered
  exact Memory.extract (height valid.rom) memWidth front valid.memory mem

end AdjacentAir.Peripherals
end Uxn.ZK.Proof.Universal

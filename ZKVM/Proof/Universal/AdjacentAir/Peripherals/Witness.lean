import ZKVM.Proof.Universal.AdjacentAir.Peripherals.Layout

/-! Witness assembly preserves the single prechallenge matrix and the
sharing of all scans across the entire auxiliary assignment. -/
namespace Uxn.ZK.Proof.Universal.AdjacentAir.Peripherals
open Geometry Cpu.Air
variable {c h k : Nat} {x : PublicInput} {y : PublicOutput}

@[noinline, nospecialize] private def prepareAll {A B C D : Type}
    (mem : A → B) (arg : A → C) (writes : A → D) (z : A) :=
  (mem z,arg z,writes z)

def join (s : Source c h k) (mem : Circuit.Witness c h (Memory.width h) 4)
    (arg : Circuit.Witness c h 1 2) : Circuit.Witness c h (width h k) 8 :=
  ⟨combineBase s.rows mem.before arg.before,
    Memory.Prepared.stage
      (prepareAll mem.after arg.after (fun z => Writes.witness (FieldAt c h) z s.events))
      (fun results => combineAux results.1 results.2.1 (Writes.columns results.2.2))⟩

def witness (x : PublicInput) (rs : List Sample) (s : Source c h k) :
    Circuit.Witness c h (width h k) 8 :=
  join s (Memory.witness c h x rs) (ArgumentSlots.witness c h x s.requests)

theorem joined (s : Source c h k) (mem : Circuit.Witness c h (Memory.width h) 4)
    (arg : Circuit.Witness c h 1 2) (z : Scalar c h) :
    (join s mem arg).after z = combineAux (mem.after z) (arg.after z)
      (Writes.columns (Writes.witness (FieldAt c h) z s.events)) := rfl

variable {v : Core c h k x} {height : bootClockBits x ≤ h} {rs : List Sample}
    {s : Source c h k}

theorem Core.Honest.queries (ok : v.Honest height y rs s)
    (mem : Memory.Before c h) (arg : ArgumentSlots.Before c h)
    (linked : ArgumentSlots.Linked arg x.logSteps s.requests) :
    Queried v (combineBase s.rows mem arg) := by
  let b := combineBase s.rows mem arg
  have copied (i : Fin (2^h)) : read b i (argWire h k 0) = ArgumentSlots.value arg i := by
    change ArgumentSlots.value (b ∘ argWire h k) i = _
    rw [show b ∘ argWire h k = arg from arg_base ..]
  have host (i : Fin (2^h)) :
      ArgumentSlots.Reports ((v.args.map (coreWire h k)).map (read b i))
        (s.requests[i.val]?.getD none) := by
    change ArgumentSlots.Reports (v.args.map (read (b ∘ coreWire h k) i)) _
    rw [show b ∘ coreWire h k = s.rows from core_base ..]
    exact ok.reports i
  exact (ArgumentSlots.linked_iff _ _ b arg copied ok.size host).mp linked

theorem Core.Honest.assemble (ok : v.Honest height y rs s) (rom : x.rom.size ≤ 0xff00)
    (fits : Padding.Fits x rs) (z : Scalar c h)
    (mem : Circuit.Witness c h (Memory.width h) 4) (arg : Circuit.Witness c h 1 2)
    (slot : Memory.Linked mem.before x rs)
    (memory : (Memory.layout c h z).air.Valid (Fin.append mem.before (mem.after z)))
    (linked : ArgumentSlots.Linked arg.before x.logSteps s.requests)
    (args : (ArgumentSlots.layout c h x z).air.Valid (Fin.append arg.before (arg.after z))) :
    let t := join s mem arg
    (Peripherals.layout v y z).Valid (Fin.append t.before (t.after z)) := by
  obtain ⟨boot,suffix⟩ := (BootSlots.linked_iff _ (mem.after z) height fits).mp slot
  have copied := copied_of_links v ok.slots suffix
  have written := Writes.append_complete _ _ _ _ ok.linked ok.ordered z
  dsimp only
  rw [valid_iff,joined]
  change Parts v y z (combineBase s.rows mem.before arg.before) _
  constructor
  · rw [core_base]; exact ok.valid
  · exact rom
  · rw [core_base,mem_base]; exact copied
  · exact ok.queries _ _ linked
  · rw [mem_base,mem_aux]; exact memory
  · rw [mem_base,mem_aux]; exact boot
  · rw [arg_base,arg_aux]; exact args
  · rw [core_base,write_aux]; exact written

theorem complete (ok : v.Honest height y rs s) (rom : x.rom.size ≤ 0xff00)
    (cells : (Arguments.table x).length ≤ 2^h) (fits : Padding.Fits x rs)
    (consistent : Consistent (initial x) (traffic rs)) (z : Scalar c h) :
    let t := witness x rs s
    (layout v y z).Valid (Fin.append t.before (t.after z)) := by
  obtain ⟨linked,args⟩ := ArgumentSlots.complete ok.size cells ok.sublist z
  exact ok.assemble rom fits z _ _ (Memory.linked c h x rs)
    (Memory.complete height fits rom consistent z) linked args

theorem honest (a : Run) {v : Core c h k a.input} {height : bootClockBits a.input ≤ h}
    (ok : v.Honest height a.output (trace cpu a.input a.stdin).rows s)
    (cells : (Arguments.table a.input).length ≤ 2^h) (z : Scalar c h) :
    let t := witness a.input (trace cpu a.input a.stdin).rows s
    (layout v a.output z).Valid (Fin.append t.before (t.after z)) := by
  obtain ⟨rom,_,chain,perm⟩ := execution.honest a
  exact complete ok rom cells (Padding.trace_fits _ _) (sort_correct.2.2 _ _ _ perm chain) z

end Uxn.ZK.Proof.Universal.AdjacentAir.Peripherals

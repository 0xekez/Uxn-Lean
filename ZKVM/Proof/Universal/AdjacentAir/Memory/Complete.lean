import ZKVM.Proof.Universal.AdjacentAir.Memory.Generate

/-! Completeness for every challenge, including those equal to a packet. -/
namespace Uxn.ZK.Proof.Universal.AdjacentAir.Memory
open Geometry Cpu.Air MemoryAir
variable {c h : Nat} {x : PublicInput} {rs : List Sample}

namespace Prepared
variable (p : Prepared h)

theorem slot_matches (ok : p.Correct x rs) (i : Fin (2^h)) :
    Padding.Matches (p.slots i) (p.time i) := by
  have fill : Padding.Fills (List.ofFn p.slots) (List.ofFn p.time) := by
    rw [ok.slots,ok.time]
    exact Padding.fills _ _
  have step := (List.forall₂_iff_get.mp fill).2 i.val (by simp) (by simp)
  simpa only [List.get_eq_getElem,List.getElem_ofFn] using step

theorem sorted_ok (ok : p.Correct x rs) (rom : x.rom.size ≤ 0xff00)
    (consistent : Consistent (initial x) (traffic rs)) (c : Nat) :
    Vanish (checks none ((List.ofFn (p.rows c)).map BootRow.expand)) := by
  have valid : Consistent blank (List.ofFn p.time) := by
    rw [ok.time]
    exact (Padding.consistent_iff x rom h rs).mpr consistent
  have clocks : ∀ e ∈ List.ofFn p.ordered, e.2 < 2^h := by
    intro e he
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
    exact p.clocks ok 1 i
  obtain ⟨lookup,align⟩ := witness_ok (FieldAt c h) blank none _ clocks
  rw [rows,sortedRows_eq,BootRow.roundtrip]
  refine (MemoryAir.correct (FieldAt c h) blank none _ (by simp) lookup).mpr ⟨_,align,?_⟩
  rw [ok.ordered]
  exact sort_correct.2.1 _ _ valid

theorem ready (ok : p.Correct x rs) (rom : x.rom.size ≤ 0xff00)
    (consistent : Consistent (initial x) (traffic rs)) (a : After c h) :
    Ready (Fin.append (p.before c) a) := by
  have good := ordered_complete (p.rows c) (p.sorted_ok ok rom consistent c) rfl
  have same (i : Fin (2^h)) : data (Fin.append (p.before c) a) i = p.row c i := by
    rw [data_append,fields_before]
  rw [Ready]
  simp only [same]
  refine ⟨fun i => ?_,good.1,good.2,fun i next => (previous_succ _ i next).symm⟩
  have typed : (adapter h).slot.map (read (Fin.append (p.before c) a) i) =
      Cpu.Slot.encode (Scalar c h) (p.slots i) :=
    congrArg Base.slot (same i)
  apply ((adapter h).correct c i _ _ typed).mpr
  exact ⟨p.time i,p.slot_matches ok i,congrArg Base.pad (same i),congrArg Base.source (same i)⟩

theorem typed (a : After c h) (j : Fin 2) (i : Fin (2^h)) :
    (streams h j).get (read (Fin.append (p.before c) a) i) =
      Packet.honest (Scalar c h) h (p.events j i) := by
  have eq : j = 0 ∨ j = 1 := by omega
  rcases eq with rfl|rfl
  · rw [source_get,read_append,cells_append,← fields,fields_before]
    rfl
  · rw [sorted_get,read_append,cells_append,← fields,fields_before]
    rfl

theorem scans (z : Scalar c h) (j : Fin 2) (i : Fin (2^h)) :
    Scan.before (streams h) (Fin.append (p.before c) (p.after z)) j i =
      priorProduct (p.running z j) i ∧
    Scan.after (streams h) (Fin.append (p.before c) (p.after z)) j i =
      p.running z j i := by
  rw [Scan.before,Scan.after,read_append,after,unrollProducts,read_matrix]
  simp only [streams,Fin.append_right]
  have eq : j = 0 ∨ j = 1 := by omega
  rcases eq with rfl|rfl <;> exact ⟨rfl,rfl⟩

theorem connected (z : Scalar c h) :
    Scan.Connected (streams h) (Fin.append (p.before c) (p.after z)) := by
  constructor
  · intro j
    rw [(p.scans z j _).1]
    rfl
  · intro j i next
    rw [(p.scans z j _).2,(p.scans z j _).1]
    simp [priorProduct]

theorem products (z : Scalar c h) :
    Scan.products (streams h) (Fin.append (p.before c) (p.after z)) =
    MemoryPackets.rows (MemoryPackets.encode (FieldAt c h))
      (List.ofFn (p.events 0)) (List.ofFn (p.events 1)) z := by
  have eq j : Scan.after (streams h) (Fin.append (p.before c) (p.after z)) j =
      p.running z j := funext fun i => (p.scans z j i).2
  rw [Scan.products,eq,eq,running_eq,running_eq]
  rfl

theorem valid (ok : p.Correct x rs) (rom : x.rom.size ≤ 0xff00)
    (consistent : Consistent (initial x) (traffic rs)) (z : Scalar c h) :
    (layout c h z).air.Valid (Fin.append (p.before c) (p.after z)) := by
  rw [valid_iff,Scan.checked_iff _ _ z p.events (p.typed _) (p.clocks ok),products]
  exact ⟨p.ready ok rom consistent _,p.connected z,
    MemoryPackets.rows_checked _ (p.permutation ok) z⟩

end Prepared

theorem complete (height : bootClockBits x ≤ h) (fits : Padding.Fits x rs)
    (rom : x.rom.size ≤ 0xff00) (consistent : Consistent (initial x) (traffic rs))
    (z : Scalar c h) :
    let t := witness c h x rs
    (layout c h z).air.Valid (Fin.append t.before (t.after z)) :=
  (prepare h x rs).valid (Prepared.correct height fits) rom consistent z

theorem honest (a : Run) (height : bootClockBits a.input ≤ h) (z : Scalar c h) :
    let t := witness c h a.input (trace cpu a.input a.stdin).rows
    FrontOK t.before a.input a.output ∧
      (layout c h z).air.Valid (Fin.append t.before (t.after z)) := by
  obtain ⟨rom,ticks,chain,perm⟩ := execution.honest a
  have fits := Padding.trace_fits a.input a.stdin
  exact ⟨⟨rom,_,ticks,fits.2,linked c h _ _⟩,
    complete height fits rom (sort_correct.2.2 _ _ _ perm chain) z⟩

end Uxn.ZK.Proof.Universal.AdjacentAir.Memory

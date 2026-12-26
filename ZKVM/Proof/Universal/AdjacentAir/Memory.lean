import ZKVM.Proof.Universal.AdjacentAir.Clock

/-!
Composition of padding, public boot writes and both product scans.
The height may exceed the minimum for the execution bound. Neither
the physical row count nor any time offset depends on the private
number of steps or the number of active slots.
-/
namespace Uxn.ZK.Proof.Universal.AdjacentAir.Padding
open Geometry Proximity Cpu.Air MemoryAir
variable {c h k : Nat} {x : PublicInput} {rs : List Sample}

def events (x : PublicInput) (h : Nat) (rs : List Sample) := fill 0 (schedule x h rs)

theorem events_length (height : bootClockBits x ≤ h) (fits : Fits x rs) :
    (events x h rs).length = 2^h :=
  (fills 0 (schedule x h rs)).length_eq.symm.trans (length height fits)

private theorem zipIdx (t : Lane Access (2^h)) :
    (List.ofFn t).zipIdx = List.ofFn (fun i => (t i,i.val)) := by
  apply List.ext_getElem (by simp)
  intro i ha hb
  simp only [List.getElem_zipIdx,List.getElem_ofFn,Nat.zero_add]

/-- The claimed CPU slot at each physical index is fixed by the base
trace, via `prefix_at` and `scheduled_at`. -/
def Linked (a : Adapter k h) (m : Matrix c h k) (x : PublicInput) (rs : List Sample) : Prop :=
  ∀ n : Fin (2^h), a.slot.map (read m n) =
    Cpu.Slot.encode (Scalar c h) ((schedule x h rs)[n.val]?.getD none)

theorem extract (a : Adapter k h) (m : Matrix c h k) (height : bootClockBits x ≤ h)
    (fits : Fits x rs) (typed : Linked a m x rs)
    (ok : ∀ n, Vanish ((a.block c).run (point c h n) (read m n))) :
    ∃ xs, Fills (schedule x h rs) xs ∧
      List.ofFn (fun n => a.packet.map (read m n)) =
        xs.zipIdx.map (Packet.honest (Scalar c h) h) := by
  have len := length height fits
  have per n := (a.correct c n (read m n) _ (typed n)).mp (ok n)
  choose t rel _packet using per
  refine ⟨List.ofFn t,?_,?_⟩
  · apply List.forall₂_iff_get.mpr
    refine ⟨by simpa,?_⟩
    intro i hi _
    have r := rel ⟨i,by omega⟩
    simpa only [List.getElem?_eq_getElem hi,Option.getD_some,List.get_eq_getElem,
      List.getElem_ofFn] using r
  · rw [zipIdx,List.map_ofFn]
    exact congrArg List.ofFn (funext fun n => (_packet n).2)

def test (w : Scan.Wiring k h) (m : Matrix c h k) : Batch.Check (Scalar c h) :=
  .permutation (List.ofFn (Scan.data w m 0)) (List.ofFn (Scan.data w m 1))

/-- Soundness for the actual cells of a shared matrix. The permutation
test reads just the two packet projections. Every other auxiliary cell,
including the two scans, may depend on the challenge. -/
theorem memory_sound (a : Adapter k h) (w : Scan.Wiring k h) (m : Matrix c h k)
    (height : bootClockBits x ≤ h) (wide : 33+h ≤ (FieldAt c h).width)
    (fits : Fits x rs) (rom : x.rom.size ≤ 0xff00)
    (typed : Linked a m x rs) (ok : ∀ n, Vanish ((a.block c).run (point c h n) (read m n)))
    (wire : (w 0).packet = a.packet)
    (table : List (BootRow (Scalar c h) h))
    (packets : List.ofFn (fun n => (w 1).get (read m n)) =
      (table.map BootRow.expand).map MemoryAir.Row.packet)
    (ordered : Vanish (checks none (table.map BootRow.expand)))
    {z : Scalar c h} (valid : (Scan.layout w c h z).air.Valid m)
    (safe : (test w m).SoundAt z) :
    Consistent (initial x) (traffic rs) := by
  obtain ⟨xs,pad,inputs⟩ := extract a m height fits typed ok
  have size := pad.length_eq.symm.trans (length height fits)
  have times : ∀ e ∈ xs.zipIdx, e.2 < 2^h :=
    fun _ mem => (List.snd_lt_of_mem_zipIdx mem).trans_le size.le
  obtain ⟨ys,align,chain⟩ := (MemoryAir.correct (FieldAt c h) blank none _ (by simp)
    (BootRow.lookups _ none table)).mp ordered
  obtain ⟨_,t,scan⟩ := (Scan.valid_iff w m z).mp valid
  have perm : (List.ofFn (Scan.data w m 0)).Perm (List.ofFn (Scan.data w m 1)) :=
    safe (((scan_law _).2 _ _ _ _ (scan 0)).trans ((scan_law _).2 _ _ _ _ (scan 1)).symm)
  have packed (j : Fin 2) : List.ofFn (Scan.data w m j) =
      (List.ofFn (fun n => (w j).get (read m n))).map (linear (basis (FieldAt c h) (33+h))) :=
    (List.map_ofFn ..).symm
  have p0 : List.ofFn (fun n => (w 0).get (read m n)) =
      xs.zipIdx.map (Packet.honest (Scalar c h) h) := by
    unfold Scan.Stream.get
    rw [wire,inputs]
  rw [packed 0,packed 1,p0,packets,align.packets,encoded _ times,encoded _ align.clocks] at perm
  exact (ordered_iff x rom h rs).mpr
    ⟨xs,ys,pad,(MemoryPackets.perm_of_encoded
      (MemoryPackets.encode_injOn_trace (FieldAt c h) wide size.le align.clocks) perm).symm,chain⟩

end Uxn.ZK.Proof.Universal.AdjacentAir.Padding

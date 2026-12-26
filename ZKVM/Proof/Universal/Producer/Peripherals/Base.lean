import ZKVM.Proof.Universal.Producer.Peripherals.Previous
import ZKVM.Proof.Universal.Producer.Peripherals.Lanes
import ZKVM.Proof.Universal.Producer.Peripherals.Time

/-! Assemble all 178 + 4h committed memory columns from four narrow
record streams. No random access to the full trace is required. -/
namespace Uxn.ZK.Proof.Universal.Producer.Peripherals
open Compute Uxn.ZK.Proof.Stream Geometry Arithmetic AdjacentAir Adjacent
open MemoryAir (Packet)
open private limit from ZKVM.Proof.Universal.MemoryAir.Packet

variable {I : Type} {e : Uxn.ZK.Proof.Stream.Source I} {u : Env I} {c h : I → Nat}
    {f : I → Proximity.Binary} {p : Prepared h}

theorem slotLane {a : I → Option Universal.Access} (r : Ready u f)
    (data : Computes u (fun i => slotRegister.put (a i))) :
    Lanes u f (fun i => Cpu.Slot.layout.symm (Cpu.Slot.encode (f i).K (a i))) := by
  refine (fieldBits (b := fun i => slotBits (a i)) r data).eq ?_
  exact fun _ => congrArg List.ofFn (mapSlot _ _)

theorem packetLane {t : I → Entry} (r : Ready u f)
    (data : Computes u (fun i => entry (h i) (t i))) :
    Lanes u f (fun i => (Memory.packet _ (h i)).symm (Packet.honest (f i).K (h i) (t i))) := by
  have ev := Fixed.get (x := fun i => (t i).1) accessRegister data.first
  have clk : Digits u h (fun i => (t i).2) := data.second
  exact attach (attach (attach (byteLane r (ev.map fun x => MemoryAir.addr x.addr))
    (byteLane r (ev.map fun x => x.old))) (byteLane r (ev.map fun x => x.new))) (clockLane r clk)

theorem fixedLess {n : Nat} {a b : I → BitVec n}
    (r : Ready u f) (x : Fixed u a) (y : Fixed u b) :
    Lanes u f (fun i => MemoryAir.Less.honest (f i).K (a i) (b i)) :=
  fixedBits r (x.pair y) (fun p (j : Fin (n+1)) =>
    decide (p.1.toNat % 2^j.val < p.2.toNat % 2^j.val))

set_option maxHeartbeats 600000 in
theorem baseRow (r : Ready u (F c h)) (j : (i : I) → Fin (2^h i))
    (slots : Computes u (fun i => slotRegister.put ((p i).slots (j i))))
    (source : Computes u (fun i => entry (h i) ((p i).events 0 (j i))))
    (current : Computes u (fun i => entry (h i) ((p i).ordered (j i))))
    (prev : Computes u (fun i => entry (h i) (prior (p i).ordered (j i)))) :
    Lanes u (F c h) (fun i => (Memory.base _ (h i)).symm ((p i).row (c i) (j i))) := by
  have a := Fixed.get slotRegister slots
  have b := Fixed.get (x := fun i => ((p i).events 0 (j i)).1) accessRegister source.first
  have x := Fixed.get (x := fun i => (prior (p i).ordered (j i)).1) accessRegister prev.first
  have y := Fixed.get (x := fun i => ((p i).ordered (j i)).1) accessRegister current.first
  have tx : Digits u h (fun i => (prior (p i).ordered (j i)).2) := prev.second
  have ty : Digits u h (fun i => ((p i).ordered (j i)).2) := current.second
  have pad := byteLane r ((a.pair b).map fun z => Padding.padByte z.1 z.2)
  have lhs := x.map (fun ev => MemoryAir.addr ev.addr)
  have rhs := y.map (fun ev => MemoryAir.addr ev.addr)
  have bounds := fixedLess r rhs (Fixed.const u limit)
  have addr := fixedLess r lhs rhs
  have lt := timeLess r tx ty
  have first := attach (attach (slotLane r slots) pad) (packetLane r source)
  have second := attach (attach (packetLane r current) bounds) (attach addr lt)
  refine (attach (attach first second) (packetLane r prev)).eq fun i => ?_
  simp only [Memory.Prepared.row,prior_packet]
  have link := prior_link (c := c i) (p i) (j i)
  change List.ofFn _ = List.ofFn (Fin.append (Fin.append _
    (Fin.append _ (Fin.append ((p i).rows (c i) (j i)).link.address
      ((p i).rows (c i) (j i)).link.time))) _)
  rw [link]
  rfl

theorem memoryBefore (d : Grid e u c h) (slots : SlotTable e p)
    (source : EntryTable e (fun i => (p i).events 0))
    (current : EntryTable e (fun i => (p i).events 1)) :
    Batch.Matrix e (F c h) (fun i => (p i).before (c i)) := by
  have prev := preceding (v := fun i => (p i).ordered) current
  refine (Batch.Table.zip (Batch.Table.zip slots source) (Batch.Table.zip current prev)).map d.params ?_
  intro J a g x access _ data
  have localRow := baseRow (p := fun i => p (g i)) (c := c ∘ g) (d.ready.pull access)
    (fun i => index (x i)) data.first.first data.first.second data.second.first data.second.second
  refine localRow.data.congr fun i => ?_
  simp only [Batch.row_eq,Memory.Prepared.before,Memory.Prepared.unroll,Memory.Prepared.matrix,
    Vector.getElem_ofFn]
  rfl

end Uxn.ZK.Proof.Universal.Producer.Peripherals

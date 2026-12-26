import ZKVM.Proof.Universal.GateMachine.Vector

/-! Packet fields are physically contiguous. The public packing
basis puts the two data bytes before the address and timestamp. -/
namespace Uxn.ZK.Proof.Universal.GateMachine
open Arithmetic Compute Proximity AdjacentAir MemoryAir
open Uxn.ZK.Proof.Domain (Known)
open Producer.Peripherals (attach)
variable {I : Type} {u : Env I} {f : I → Binary} {h : I → Nat}

structure PacketData (u : Env I) (f : I → Binary) {h : I → Nat}
    (p : (i : I) → Packet (f i).K (h i)) : Prop where
  addr : Vec u f (fun i => (p i).addr)
  old : Vec u f (fun i => (p i).old)
  new : Vec u f (fun i => (p i).new)
  time : Vec u f (fun i => (p i).time)

namespace PacketData
variable {p : (i : I) → Packet (f i).K (h i)}

theorem fields (w : Width u f) {r : (i : I) → Fin (33+h i) → (f i).K}
    (data : Vec u f r) : PacketData u f (fun i => Memory.packet _ (h i) (r i)) := by
  have x := Vec.left data w (.const _ 33)
  have q := Vec.left (m := fun _ => 25) (n := fun _ => 8) x w (.const _ 25)
  exact ⟨Vec.left (m := fun _ => 17) (n := fun _ => 8) q w (.const _ 17),
    Vec.right (m := fun _ => 17) (n := fun _ => 8) q w (.const _ 17),
    Vec.right (m := fun _ => 25) (n := fun _ => 8) x w (.const _ 25),
    Vec.right data w (.const _ 33)⟩

theorem words (v : PacketData u f p) :
    Vec u f (fun i => (Memory.packet _ (h i)).symm (p i)) :=
  attach (attach (attach v.addr v.old) v.new) v.time

private theorem lanes {R : Type} {n : Nat} (p : Packet R n) :
    Fin.append (Fin.append (Fin.append p.new p.old) p.addr) p.time = p.lane := by
  funext j
  cases j using Fin.addCases with
  | right j =>
    rw [Fin.append_right,Packet.lane]
    simp [Fin.val_natAdd]
    split_ifs <;> first | omega | rfl
  | left j =>
    rw [Fin.append_left]
    cases j using Fin.addCases with
    | right j =>
      rw [Fin.append_right,Packet.lane]
      simp only [Fin.val_castAdd,Fin.val_natAdd]
      split_ifs <;> first | omega | congr 1; exact Fin.ext (by simp)
    | left j =>
      rw [Fin.append_left]
      cases j using Fin.addCases with
      | left j => simp [Packet.lane]
      | right j =>
        rw [Fin.append_right,Packet.lane]
        simp only [Fin.val_castAdd,Fin.val_natAdd]
        split_ifs <;> first | omega | congr 1; exact Fin.ext (by simp)

theorem pack (v : PacketData u f p) (ready : Ready u f) :
    Value u f (fun i => linear (basis (f i) _) (p i)) := by
  have bits : Vec u f (fun i => (p i).lane) :=
    (attach (attach (attach v.new v.old) v.addr) v.time).eq fun i =>
      congrArg List.ofFn (lanes (p i))
  exact Vec.dot bits ready

open private limit from ZKVM.Proof.Universal.MemoryAir.Packet in
theorem checks {w : (i : I) → Fin 18 → (f i).K} (v : PacketData u f p) (ready : Ready u f)
    (range : Vec u f w) :
    Known u f (fun i => Packet.residuals (p i) (w i)) := by
  have fields := ((Vec.checks v.addr ready).append (Vec.checks v.old ready)).append
    (Vec.checks v.new ready)
  have bound := Producer.Peripherals.byteLane ready (Fixed.const u limit)
  have last := range.lookup ready.width (fun _ => Fin.last 17) (.const _ 17)
  exact (((fields.append (Vec.checks v.time ready)).append
    (Vec.comparison v.addr bound range ready)).append (Known.singleton (last.sub ready.one)))

end PacketData

structure CellData (u : Env I) (f : I → Binary) {h : I → Nat}
    (m : (i : I) → Memory.Base (f i).K (h i)) : Prop where
  slot : Vec u f (fun i => Cpu.Slot.layout.symm (m i).slot)
  pad : Vec u f (fun i => (m i).pad)
  source : PacketData u f (fun i => (m i).source)
  current : PacketData u f (fun i => (m i).sorted.packet)
  range : Vec u f (fun i => (m i).sorted.range)
  address : Vec u f (fun i => (m i).sorted.link.address)
  clock : Vec u f (fun i => (m i).sorted.link.time)
  prev : PacketData u f (fun i => (m i).prev)

theorem cells (w : Width u f) (ht : Count u h)
    {r : (i : I) → Fin (Memory.width (h i)+4) → (f i).K} (data : Vec u f r) :
    CellData u f (fun i => Memory.cells (r i)) := by
  have n := (Count.const u 33).add ht
  have x := (Count.const u 42).add n
  have y := n.add (.const _ 18)
  have k := y.add ((Count.const u 18).add ht.succ)
  have d := x.add k
  have base := Vec.left data w (d.add n)
  have start := Vec.left base w d
  have left := Vec.left start w x
  have right := Vec.right start w x
  have slot := Vec.left left w (.const _ 42)
  have hi := Vec.left right w y
  have lo := Vec.right right w y
  have a : Vec u f (fun i => (Memory.cells (r i)).slot |> Cpu.Slot.layout.symm) := by
    have words := Vec.left (m := fun _ => 34) (n := fun _ => 8) slot w (.const _ 34)
    exact words.eq fun i => congrArg List.ofFn (Cpu.Slot.layout.symm_apply_apply _).symm
  exact ⟨a,Vec.right (m := fun _ => 34) (n := fun _ => 8) slot w (.const _ 34),
    PacketData.fields w (Vec.right left w (.const _ 42)),
    PacketData.fields w (Vec.left hi w n),Vec.right hi w n,
    Vec.left lo w (.const _ 18),Vec.right lo w (.const _ 18),
    PacketData.fields w (Vec.right base w d)⟩

end Uxn.ZK.Proof.Universal.GateMachine

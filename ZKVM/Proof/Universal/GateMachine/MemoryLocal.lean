import ZKVM.Proof.Universal.GateMachine.Packets
import ZKVM.Proof.Universal.GateMachine.Clock
import ZKVM.Proof.Universal.GateMachine.Layout

/-! Evaluate all chronological and sorted memory residuals on arbitrary
field cells. These calculations also apply away from the witness grid,
where none of the slot or packet wires may be assumed to be bits. -/
namespace Uxn.ZK.Proof.Universal.GateMachine
open Compute Arithmetic Geometry Proximity AdjacentAir
open Uxn.ZK.Proof.Domain (Known)

variable {I : Type} {u : Env I} {f : I → Binary} {h : I → Nat}

structure SlotData (u : Env I) (f : I → Binary) (s : (i : I) → Cpu.Slot (f i).K) : Prop where
  active : Value u f (fun i => (s i).active)
  addr : Vec u f (fun i => (s i).addr)
  old : Vec u f (fun i => (s i).old)
  new : Vec u f (fun i => (s i).new)

theorem slotData (w : Width u f) {r : (i : I) → Fin 34 → (f i).K}
    (data : Vec u f r) : SlotData u f (fun i => Cpu.Slot.layout (r i)) := by
  have head := Vec.left (m := fun _ => 1) (n := fun _ => 33) data w (.const _ 1)
  have tail := Vec.right (m := fun _ => 1) (n := fun _ => 33) data w (.const _ 1)
  have bytes := Vec.right (m := fun _ => 17) (n := fun _ => 16) tail w (.const _ 17)
  exact ⟨head.lookup w (fun _ => 0) (.const _ 0),
    Vec.left (m := fun _ => 17) (n := fun _ => 16) tail w (.const _ 17),
    Vec.left (m := fun _ => 8) (n := fun _ => 8) bytes w (.const _ 8),
    Vec.right (m := fun _ => 8) (n := fun _ => 8) bytes w (.const _ 8)⟩

namespace CellData
variable {m : (i : I) → Memory.Base (f i).K (h i)} (v : CellData u f m) (field : Ready u f)
include v field

theorem adapt {t : (i : I) → Fin (h i) → (f i).K} (clock : Vec u f t) :
    Known u f (fun i => Padding.residuals (m i).slot (m i).pad (t i) (m i).source) := by
  have data : SlotData u f (fun i => (m i).slot) := by
    simpa only [Equiv.apply_symm_apply] using slotData field.width v.slot
  have checks := (Vec.checks v.pad field).append (Vec.times v.pad field data.active)
  have address := Vec.minus v.source.addr data.addr field.width
  have old := Vec.minus v.source.old (Vec.plus data.old v.pad field.width) field.width
  have new := Vec.minus v.source.new (Vec.plus data.new v.pad field.width) field.width
  have time := Vec.minus v.source.time clock field.width
  exact (((checks.append address).append old).append new).append time

theorem transition {t : (i : I) → (f i).K} (first : Value u f t) :
    Known u f (fun i => Memory.transition (t i) (m i).prev (m i).sorted) := by
  have hgt := Vec.size v.current.time
  have reset := v.address.lookup field.width (fun _ => Fin.last 17) (.const _ 17)
  have later := v.clock.lookup field.width (fun i => Fin.last (h i)) hgt
  have boundary := Known.singleton ((field.mul (field.one.sub reset) (field.one.sub later)).sub first)
  have address := Vec.times (Vec.minus v.prev.addr v.current.addr field.width)
    field (field.one.sub reset)
  have delta := Vec.minus (Vec.constant (.const _ 8) field.zero) v.prev.new field.width
  have update := Vec.plus v.prev.new (Vec.times delta field reset) field.width
  have old := Vec.minus v.current.old update field.width
  have a := Vec.comparison v.prev.addr v.current.addr v.address field
  have b := Vec.comparison v.prev.time v.current.time v.clock field
  exact (v.current.checks field v.range).append ((a.append b).append
    ((boundary.append address).append old))

end CellData

variable {c : I → Nat} {j : (i : I) → Fin (h i+1)} {t : (i : I) → Scalar (c i) (h i)}

theorem primary (p : Site u c h j t) :
    Evaluated p (fun i => Memory.primary (c i) (h i)) where
  body r data := by
    have all := cells p.ready.width p.height data
    exact (all.adapt p.ready p.clock).append (all.transition p.ready p.first)
  entry _ data := (cells p.ready.width p.height data).current.old
  exit _ _ := Known.none _ _
  input r data := by
    refine (cells p.ready.width p.height data).prev.words.eq fun i => ?_
    exact congrArg List.ofFn (Memory.packet_map (Memory.columns (h i)).prev (r i))
  output r data := by
    refine (cells p.ready.width p.height data).current.words.eq fun i => ?_
    exact congrArg List.ofFn (Memory.packet_map (Memory.columns (h i)).sorted.packet (r i))

end Uxn.ZK.Proof.Universal.GateMachine

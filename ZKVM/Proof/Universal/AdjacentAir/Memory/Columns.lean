import ZKVM.Proof.Universal.AdjacentAir.Memory
import ZKVM.Proof.Universal.Cpu.Layout

/-!
One physical memory event per row. The base matrix stores a 34-cell
CPU slot, 8 padding bits, chronological packet, sorted packet, address
range comparison, address comparison, time comparison, and the previous
sorted packet. Packets have address, old byte, new byte and clock in that
order. The four auxiliary cells are previous left, previous right, next
left and next right running products.
-/
namespace Uxn.ZK.Proof.Universal.AdjacentAir.Memory
open Cpu.Air MemoryAir Cpu.Layout
variable {R S : Type} {h : Nat}

structure Base (R : Type) (h : Nat) where
  slot : Cpu.Slot R
  pad : Lane R 8
  source : Packet R h
  sorted : BootRow R h
  prev : Packet R h

def width (h : Nat) := 34+8+(33+h)+(33+h+18+(18+(h+1)))+(33+h)

theorem width_eq (h : Nat) : width h = 178 + 4*h := by unfold width; omega

def packet (R : Type) (h : Nat) : Cpu.Layout R (33+h) (Packet R h) :=
  (pair (pair (pair (word 17) (word 8)) (word 8)) (word h)).trans
    ⟨fun ⟨⟨⟨a,b⟩,c⟩,t⟩ => ⟨a,b,c,t⟩,fun p => (((p.addr,p.old),p.new),p.time),
      fun _ => rfl,fun _ => rfl⟩

private def sorted (R : Type) (h : Nat) :
    Cpu.Layout R (33+h+18+(18+(h+1))) (BootRow R h) :=
  (pair (pair (packet R h) (word 18)) (pair (word 18) (word (h+1)))).trans
    ⟨fun ⟨⟨p,a⟩,b,t⟩ => ⟨p,a,⟨b,t⟩⟩,
      fun r => ((r.packet,r.range),r.link.address,r.link.time),fun _ => rfl,fun _ => rfl⟩

def base (R : Type) (h : Nat) : Cpu.Layout R (width h) (Base R h) :=
  (pair (pair (pair (pair Cpu.Slot.layout (word 8)) (packet R h)) (sorted R h))
    (packet R h)).trans
    ⟨fun ⟨⟨⟨⟨s,u⟩,p⟩,r⟩,q⟩ => ⟨s,u,p,r,q⟩,
      fun b => ((((b.slot,b.pad),b.source),b.sorted),b.prev),fun _ => rfl,fun _ => rfl⟩

def cells (r : Lane R (width h + 4)) : Base R h :=
  base R h (r ∘ Fin.castAdd 4)

def columns (h : Nat) := cells (h := h) (id : Lane (Fin (width h+4)) (width h+4))

def adapter (h : Nat) : Padding.Adapter (width h+4) h :=
  let m := columns h
  ⟨m.slot,m.pad,m.source⟩

def streams (h : Nat) : Scan.Wiring (width h+4) h := fun j =>
  ⟨if j = 0 then (columns h).source else (columns h).sorted.packet,
    Fin.natAdd (width h) ⟨j.val,by omega⟩,Fin.natAdd (width h) ⟨2+j.val,by omega⟩⟩

@[simp] theorem source_get (r : Lane R (width h+4)) :
    (streams h 0).get r = (cells r).source := rfl

@[simp] theorem sorted_get (r : Lane R (width h+4)) :
    (streams h 1).get r = (cells r).sorted.packet := rfl

theorem cells_append (b : Lane R (width h)) (a : Lane R 4) :
    cells (Fin.append b a) = base R h b := by
  unfold cells
  rw [show Fin.append b a ∘ Fin.castAdd 4 = b from funext (Fin.append_left b a)]

theorem packet_map (p : Packet R h) (g : R → S) :
    (packet S h).symm (p.map g) = g ∘ (packet R h).symm p := by
  apply (packet S h).injective
  rw [Equiv.apply_symm_apply]
  have eq : packet S h (g ∘ (packet R h).symm p) =
      (packet R h ((packet R h).symm p)).map g := rfl
  rw [eq,Equiv.apply_symm_apply]

end Uxn.ZK.Proof.Universal.AdjacentAir.Memory

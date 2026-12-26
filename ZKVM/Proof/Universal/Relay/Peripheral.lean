import ZKVM.Proof.Universal.Relay.Defs

/-! Split the cross-row constraints by commitment. The sorted-memory
link uses only base cells. The four running products use only the
eight auxiliary cells, in memory, arguments and write order. -/
namespace Uxn.ZK.Proof.Universal.Relay
open Cpu.Air AdjacentAir Geometry Peripherals
variable {c h k l m n u w : Nat} {x : PublicInput}

/-- The previous sorted packet is the input to a row. Its current
sorted packet is the output. Both are committed before the challenge. -/
def mem (c h k : Nat) : Pair c h (width h k) (33+h) :=
  let b := Memory.base (Fin (Memory.width h)) h id
  let p := (Memory.packet (Fin (Memory.width h)) h).symm
  ⟨Port.pick (memWire h k ∘ p b.prev),Port.pick (memWire h k ∘ p b.sorted.packet)⟩

private def products (c h : Nat) : Pair c h 8 2 :=
  ⟨Port.pick (memAux ∘ Fin.castAdd 2),Port.pick (memAux ∘ Fin.natAdd 2)⟩

private def scan (c h : Nat) (aux : Fin 2 → Fin 8) : Pair c h 8 1 :=
  ⟨Port.pick fun _ => aux 0,Port.pick fun _ => aux 1⟩

private def append (a : Pair c h k l) (b : Pair c h k m) : Pair c h k (l+m) :=
  ⟨a.input.append b.input,a.output.append b.output⟩

def scans (c h : Nat) : Pair c h 8 4 :=
  append (products c h) (append (scan c h argAux) (scan c h writeAux))

private theorem append_links (a : Pair c h k l) (b : Pair c h k m)
    (g : Scalar c h) (r s : Lane (Scalar c h) k) :
    (append a b).Links g r s ↔ a.Links g r s ∧ b.Links g r s := by
  unfold Pair.Links
  rw [Fin.forall_fin_add]
  simp only [append,Port.append,Fin.append_left,Fin.append_right]

private theorem air_zero (v : Layout c h k l) (t : Scalar c h) (r s : Lane (Scalar c h) k) :
    v.air.run 0 t r s = v.same t r := rfl

private theorem air_link (v : Layout c h k l) (i : Fin h) (t : Scalar c h)
    (r s : Lane (Scalar c h) k) :
    Vanish (v.air.run i.succ t r s) ↔
      (Pair.mk v.input v.output).Links (Adjacent.carry c i t) r s := by
  change Vanish (v.run i.succ t r s) ↔ _
  rw [Layout.run,Fin.cases_succ,Layout.link,vanish_ofFn]
  rfl

private theorem empty_link (v : Layout c h k 0) (i : Fin h) (t : Scalar c h)
    (r s : Lane (Scalar c h) k) : Vanish (v.air.run i.succ t r s) := by
  rw [air_link]
  exact fun j => Fin.elim0 j

private theorem memory_ports (r : Lane (Scalar c h) (width h k)) (a : Lane (Scalar c h) 8) :
    let row := Fin.append (r ∘ memWire h k) (a ∘ memAux)
    (Memory.primary c h).input.run row = (mem c h k).input.run r ∧
    (Memory.primary c h).output.run row = (mem c h k).output.run r := by
  intro row
  constructor
  · change row ∘ (Memory.packet _ h).symm (Memory.columns h).prev = _
    rw [← Memory.packet_map]
    change (Memory.packet _ h).symm (Memory.cells row).prev = _
    rw [Memory.cells_append]
    exact Memory.packet_map (Memory.base (Fin (Memory.width h)) h id).prev (r ∘ memWire h k)
  · change row ∘ (Memory.packet _ h).symm (Memory.columns h).sorted.packet = _
    rw [← Memory.packet_map]
    change (Memory.packet _ h).symm (Memory.cells row).sorted.packet = _
    rw [Memory.cells_append]
    exact Memory.packet_map (Memory.base (Fin (Memory.width h)) h id).sorted.packet
      (r ∘ memWire h k)

private theorem product_ports (z : Scalar c h) (r : Lane (Scalar c h) (width h k))
    (a : Lane (Scalar c h) 8) :
    let row := Fin.append (r ∘ memWire h k) (a ∘ memAux)
    let v := Scan.layout (Memory.streams h) c h z
    v.input.run row = (products c h).input.run a ∧
    v.output.run row = (products c h).output.run a := by
  constructor
  · exact funext fun j => Fin.append_right _ _ (Fin.castAdd 2 j)
  · exact funext fun j => Fin.append_right _ _ (Fin.natAdd 2 j)

private theorem memory_link (z : Scalar c h) (i : Fin h) (t : Scalar c h)
    (r s : Lane (Scalar c h) (width h k)) (a b : Lane (Scalar c h) 8) :
    Vanish ((Memory.layout c h z).air.run i.succ t
      (Fin.append (r ∘ memWire h k) (a ∘ memAux))
      (Fin.append (s ∘ memWire h k) (b ∘ memAux))) ↔
    (mem c h k).Links (Adjacent.carry c i t) r s ∧ (products c h).Links (Adjacent.carry c i t) a b := by
  rw [air_link]
  let base := Memory.primary c h
  let aux := Scan.layout (Memory.streams h) c h z
  change (append ⟨base.input,base.output⟩ ⟨aux.input,aux.output⟩ : Pair c h _ _).Links _ _ _ ↔ _
  rw [append_links]
  simp only [base,aux,Pair.Links,(memory_ports r a).2,(memory_ports s b).1,
    (product_ports z r a).2,(product_ports z s b).1]

private theorem argument_link (x : PublicInput) (z : Scalar c h) (i : Fin h) (t : Scalar c h)
    (r s : Lane (Scalar c h) 1) (a b : Lane (Scalar c h) 8) :
    Vanish ((ArgumentSlots.layout c h x z).air.run i.succ t
      (Fin.append r (a ∘ argAux)) (Fin.append s (b ∘ argAux))) ↔
      (scan c h argAux).Links (Adjacent.carry c i t) a b := by
  have left : (ArgumentSlots.layout c h x z).input.run (Fin.append s (b ∘ argAux)) =
      (scan c h argAux).input.run b := funext fun _ => Fin.append_right s (b ∘ argAux) 0
  have right : (ArgumentSlots.layout c h x z).output.run (Fin.append r (a ∘ argAux)) =
      (scan c h argAux).output.run a := funext fun _ => Fin.append_right r (a ∘ argAux) 1
  simp only [air_link,Pair.Links,left,right]

private theorem write_link (events : Port (Scalar c h) k 10) (writes : List Host.Write)
    (z : Scalar c h) (i : Fin h) (t : Scalar c h)
    (r s : Lane (Scalar c h) k) (a b : Lane (Scalar c h) 8) :
    Vanish ((Writes.layout (Writes.lift 2 events) (Writes.appended c h k) z writes).air.run
      i.succ t (Fin.append r (a ∘ writeAux)) (Fin.append s (b ∘ writeAux))) ↔
      (scan c h writeAux).Links (Adjacent.carry c i t) a b := by
  let v := Writes.layout (Writes.lift 2 events) (Writes.appended c h k) z writes
  have left : v.input.run (Fin.append s (b ∘ writeAux)) =
      (scan c h writeAux).input.run b := funext fun _ => Fin.append_right _ _ 0
  have right : v.output.run (Fin.append r (a ∘ writeAux)) =
      (scan c h writeAux).output.run a := funext fun _ => Fin.append_right _ _ 1
  change Vanish (v.air.run _ _ _ _) ↔ _
  simp only [air_link,Pair.Links,left,right]

private theorem pre {R : Type} (r : Lane R k) (a : Lane R l) (f : Fin m → Fin k) :
    Fin.append r a ∘ (Fin.castAdd l ∘ f) = r ∘ f :=
  funext fun j => Fin.append_left _ _ (f j)

private theorem wires {R : Type} (r : Lane R k) (a : Lane R l)
    (f : Fin m → Fin k) (g : Fin n → Fin l) :
    Fin.append r a ∘ Peripherals.extend f g = Fin.append (r ∘ f) (a ∘ g) := by
  funext j
  cases j using Fin.addCases <;> simp [Peripherals.extend]

variable {v : Core c h k x} (p : Routing v u w) (y : PublicOutput) (z : Scalar c h)

include p in
theorem zero (t : Scalar c h) (r s s' : Lane (Scalar c h) (width h k + 8)) :
    (layout v y z).run 0 t r s = (layout v y z).run 0 t r s' := by
  simp only [layout,Air.append,Air.rewire,air_zero]
  rw [p.localZero _ _ (s ∘ (Fin.castAdd 8 ∘ coreWire h k))
    (s' ∘ (Fin.castAdd 8 ∘ coreWire h k))]

theorem spec (i : Fin h) (t : Scalar c h) (r s : Lane (Scalar c h) (width h k))
    (a b : Lane (Scalar c h) 8) :
    Vanish ((layout v y z).run i.succ t (Fin.append r a) (Fin.append s b)) ↔
      ((i.val < 4 → (p.page.pull (coreWire h k)).Links (Adjacent.carry c i t) r s) ∧
      (p.host.pull (coreWire h k)).Links (Adjacent.carry c i t) r s ∧
      (mem c h k).Links (Adjacent.carry c i t) r s ∧
      (scans c h).Links (Adjacent.carry c i t) a b) := by
  simp only [layout,Air.append,Air.rewire,vanish_append,empty_link,pre,wires,p.spec,
    memory_link,write_link,scans,append_links,true_and,and_assoc]
  rw [wires r a (argWire h k) argAux, wires s b (argWire h k) argAux,argument_link]
  rfl

end Uxn.ZK.Proof.Universal.Relay

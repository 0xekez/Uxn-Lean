import ZKVM.Proof.Universal.Cpu.PageLayout

namespace Uxn.ZK.Proof.Universal.Cpu.PageUnit
open Cpu.Air Proximity
variable {R : Type}

structure Data where
  regs : Regs
  accesses : List Access
  retire : Retire
  mode : SlotRouter.Mode
  value : Byte
  kind : Byte
  oldRead : Byte
  oldType : Byte
  status : Byte
  deriving DecidableEq, Repr

def Data.Valid (x : Data) := Bus.Matches (cpu x.regs) x.accesses x.retire

def Data.events (x : Data) :=
  SlotRouter.events x.mode x.accesses x.value x.kind x.oldRead x.oldType x.status

def Data.signals (x : Data) (R : Type) [Zero R] [One R] :=
  SlotRouter.Signals.encode R x.mode x.value x.kind x.oldRead x.oldType x.status

theorem Data.bounds {x : Data} (h : x.Valid) :
    x.accesses.length ≤ 13 ∧ x.retire.writes.length ≤ 1 := Body.matches_bounds _ _ _ h

theorem Data.event_bound {x : Data} (h : x.Valid) : x.events.length ≤ 13 := by
  unfold events SlotRouter.events
  cases x.mode <;> simp [(Data.bounds h).1]

/-- Disabled pages have a valid BRK transaction, and emit no memory
events. The dummy registers are private wires on these pages. -/
def Data.dummy : Data :=
  ⟨⟨0,0,0,0,none,0⟩,[⟨.ram 0,0,0⟩],⟨⟨1,0,0,0,none,0⟩,true,[]⟩,.idle,0,0,0,0,0⟩

theorem Data.dummy_valid : dummy.Valid := by
  unfold Valid dummy
  exact .read .done

theorem Data.dummy_events : dummy.events = [] := rfl

structure Matches [Zero R] [One R] (x : Data) (p : Lane R width) (i : Fin 16) : Prop where
  cpu : row.map p = Row.encode R x.regs x.accesses x.retire
  controls : ctrl.map p = x.signals R
  output : slot.map p = Slot.encode R x.events[i.val]?

variable (f : Binary)

theorem sound (u : Fin 16 → Lane f.K width) (ok : Valid u) :
    ∃ x : Data, x.Valid ∧ x.accesses.length ≤ 13 ∧ x.retire.writes.length ≤ 1 ∧
      ∀ i, Matches x (u i) i := by
  obtain ⟨r,xs,t,hr,m,hx,hw⟩ := Repeated.sound f _ ok.1
  have hcpu (i : Fin 16) : row.map (u i) = Row.encode f.K r xs t :=
    (read_row _).trans (hr i)
  have hs (i : Fin 16) (j : Fin 13) :
      (row.slots j).map (u i) = Slot.encode f.K xs[j.val]? :=
    congrArg (fun a => a.slots j) (hcpu i)
  obtain ⟨mode,v,k,a,b,status,e,_,g⟩ := (SlotRouter.typed_iff hx hs).mp ok.2
  exact ⟨⟨r,xs,t,mode,v,k,a,b,status⟩,m,hx,hw,
    fun i => ⟨hcpu i,e i,congrFun g i⟩⟩

def witness (x : Data) (i : Fin 16) : Lane f.K width :=
  layout.symm (Repeated.honest f x.regs x.accesses x.retire i,x.signals f.K,
    SlotRouter.advice f.K x.accesses i,Slot.encode f.K x.events[i.val]?)

theorem witness_cpu (x : Data) (i : Fin 16) :
    witness f x i ∘ cpuCols = Repeated.honest f x.regs x.accesses x.retire i := by
  rw [read_cpu,witness,Equiv.apply_symm_apply]

theorem witness_ctrl (x : Data) (i : Fin 16) : ctrl.map (witness f x i) = x.signals f.K := by
  rw [read_ctrl,witness,Equiv.apply_symm_apply]

theorem witness_aux (x : Data) (i : Fin 16) :
    witness f x i ∘ aux = SlotRouter.advice f.K x.accesses i := by
  rw [read_aux,witness,Equiv.apply_symm_apply]

theorem witness_slot (x : Data) (i : Fin 16) :
    slot.map (witness f x i) = Slot.encode f.K x.events[i.val]? := by
  rw [read_slot,witness,Equiv.apply_symm_apply]

theorem witness_row (x : Data) (i : Fin 16) :
    row.map (witness f x i) = Row.encode f.K x.regs x.accesses x.retire := by
  rw [read_row,witness_cpu,Repeated.honest_row]

theorem witness_matches (x : Data) (i : Fin 16) : Matches x (witness f x i) i :=
  ⟨witness_row f x i,witness_ctrl f x i,witness_slot f x i⟩

theorem complete (x : Data) (h : x.Valid) : Valid (witness f x) := by
  have hs (i : Fin 16) (j : Fin 13) :
      (row.slots j).map (witness f x i) = Slot.encode f.K x.accesses[j.val]? :=
    congrArg (fun a => a.slots j) (witness_row f x i)
  constructor
  · simp only [witness_cpu]
    exact Repeated.complete f _ _ _ h
  · apply (SlotRouter.valid_iff (Data.bounds h).1 hs (witness_ctrl f x)).mpr
    exact ⟨funext (witness_aux f x),funext (witness_slot f x)⟩

theorem padding_valid : Valid (witness f Data.dummy) := complete f _ Data.dummy_valid

end Uxn.ZK.Proof.Universal.Cpu.PageUnit

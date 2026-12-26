import ZKVM.Proof.Universal.Cpu.Groups

namespace Uxn.ZK.Proof.Universal.Cpu.Wires
open Air Groups Plan
variable {R : Type}

def atSlot (i : Fin 13) (p : Plan) : Option Call :=
  (Call.read (.ram .pc) :: p.calls)[i.val]?

/-- The number of popped bytes only affects a push address. Group
the other identical addresses even when the opcode pop counts differ. -/
def callAddress (c : Call) : Plan.Address :=
  match c with
  | .read a | .write a _ => a

def addrKey (p : Plan) (c : Call) : Plan.Address × Nat :=
  let a := callAddress c
  (a,match a with | .push _ => p.pops | _ => 0)

def newKey (i : Nat) (c : Call) : B :=
  match c with
  | .read _ => .old i
  | .write _ b => b

structure PacketTable where
  active : Table Unit
  addr : Table (Plan.Address × Nat)
  new : Table B

def enabledKey (i : Fin 13) (s : Shape) := (atSlot i (build s)).map (fun _ => ())
def addressKey (i : Fin 13) (s : Shape) := (atSlot i (build s)).map (addrKey (build s))
def writeKey (i : Fin 13) (s : Shape) := (atSlot i (build s)).map (newKey i.val)

def schedules : Vector PacketTable 13 := Vector.ofFn fun i =>
  ⟨compile (enabledKey i),compile (addressKey i),compile (writeKey i)⟩

variable [CommRing R]

def addrValue (q : Wires R) (key : Plan.Address × Nat) :=
  q.address {pops := key.2} key.1

private theorem addrValue_key (q : Wires R) (p : Plan) (c : Call) :
    q.addrValue (addrKey p c) = q.address p (callAddress c) := by
  unfold addrValue addrKey
  cases callAddress c <;> rfl

private def part (q : Wires R) (p : Plan) (i : Nat) : Option Call → Slot R
  | none => Slot.encode R none
  | some c => ⟨1,q.address p (callAddress c),q.b i,q.byte (newKey i c)⟩

private theorem get_event (q : Wires R) (p : Plan) (cs : List Call) (a i : Nat) :
    ((q.events p cs a)[i]?).getD (Slot.encode R none) = part q p (a+i) cs[i]? := by
  induction cs generalizing a i with
  | nil => simp [events,part]
  | cons c cs ih =>
    cases i with
    | zero => cases c <;> rfl
    | succ i =>
      rw [show a + i.succ = a+1+i by omega]
      cases c <;> exact ih _ _

private theorem slots_part (q : Wires R) (p : Plan) (i : Fin 13) :
    q.slots p i = part q p i.val (atSlot i p) := by
  have h := get_event q p (Call.read (.ram .pc) :: p.calls) 0 i.val
  rw [Nat.zero_add] at h
  exact h

def packetFast (q : Wires R) (i : Fin 13) : Slot R :=
  let w := q.aux.select.enabled
  let t := schedules[i.val]
  ⟨scalar w t.active (fun _ => 1),(Groups.prepare w t.addr q.addrValue).get,
    (Groups.prepare w t.active (fun _ => q.b i.val)).get,(Groups.prepare w t.new q.byte).get⟩

theorem packet_eq (q : Wires R) (i : Fin 13) : q.packetFast i = q.packet i := by
  simp only [packetFast,schedules,Vector.getElem_ofFn,packet,Slot.project]
  congr 1
  · apply scalar_eq_blend
    intro s
    rw [slots_part,enabledKey]
    cases atSlot i (build s) <;> rfl
  · apply lane_eq_mix
    intro s
    rw [slots_part,addressKey]
    cases atSlot i (build s) with
    | none => rfl
    | some c => exact (addrValue_key q (build s) c).symm
  · apply lane_eq_mix
    intro s
    rw [slots_part,enabledKey]
    cases atSlot i (build s) <;> rfl
  · apply lane_eq_mix
    intro s
    rw [slots_part,writeKey]
    cases atSlot i (build s) <;> rfl

end Uxn.ZK.Proof.Universal.Cpu.Wires

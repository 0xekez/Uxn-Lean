import ZKVM.Proof.Universal.Cpu.Air
import ZKVM.Proof.Universal.Cpu.Program

/-! Public column interface of a CPU row. Packet number and row number
supply the clock separately. Active slots form a prefix in program order.
For an inactive slot every wire is zero. A row has 615 external columns,
before the auxiliary columns of individual arithmetic gadgets. -/
namespace Uxn.ZK.Proof.Universal.Cpu
open Air

structure Slot (R : Type) where
  active : R
  addr : Lane R 17
  old : Lane R 8
  new : Lane R 8

structure Registers (R : Type) where
  pc : Lane R 16
  wsp : Lane R 8
  rsp : Lane R 8
  vector : Lane R 16
  named : R
  name : Lane R 16
  length : Lane R 16

structure Retirement (R : Type) where
  state : Registers R
  brk : R
  stdout : R
  stderr : R
  value : Lane R 8

structure Row (R : Type) where
  initial : Registers R
  slots : Fin 13 → Slot R
  final : Retirement R

variable {R S : Type}

def Slot.map (g : R → S) (p : Slot R) : Slot S :=
  ⟨g p.active,g ∘ p.addr,g ∘ p.old,g ∘ p.new⟩

def Registers.map (g : R → S) (r : Registers R) : Registers S :=
  ⟨g ∘ r.pc,g ∘ r.wsp,g ∘ r.rsp,g ∘ r.vector,g r.named,g ∘ r.name,g ∘ r.length⟩

def Retirement.map (g : R → S) (r : Retirement R) : Retirement S :=
  ⟨r.state.map g,g r.brk,g r.stdout,g r.stderr,g ∘ r.value⟩

def Row.map (g : R → S) (r : Row R) : Row S :=
  ⟨r.initial.map g,fun i => (r.slots i).map g,r.final.map g⟩

def Slot.encode (R : Type) [Zero R] [One R] : Option Access → Slot R
  | none => ⟨0,fun _ => 0,fun _ => 0,fun _ => 0⟩
  | some a => ⟨1,bits R (BitVec.ofNat 17 a.addr.code),bits R a.old,bits R a.new⟩

def Registers.encode (R : Type) [Zero R] [One R] (r : Regs) : Registers R :=
  ⟨bits R r.pc,bits R r.wsp,bits R r.rsp,bits R r.vector,liftBit r.name.isSome,
    bits R (r.name.getD 0),bits R r.length⟩

def Retirement.encode (R : Type) [Zero R] [One R] (r : Retire) : Retirement R :=
  match r.writes with
  | [.stdout b] => ⟨Registers.encode R r.state,liftBit r.brk,1,0,bits R b.toBitVec⟩
  | [.stderr b] => ⟨Registers.encode R r.state,liftBit r.brk,0,1,bits R b.toBitVec⟩
  | _ => ⟨Registers.encode R r.state,liftBit r.brk,0,0,fun _ => 0⟩

def Row.encode (R : Type) [Zero R] [One R] (r : Regs) (xs : List Access) (t : Retire) : Row R :=
  ⟨Registers.encode R r,fun i => Slot.encode R xs[i.val]?,Retirement.encode R t⟩

def Row.width := 81 + 13*34 + 92

end Uxn.ZK.Proof.Universal.Cpu

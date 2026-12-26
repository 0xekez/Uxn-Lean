import ZKVM.Interpreter.Events
import ZKVM.ZK

/-! One address space for instruction fetches, stack traffic and host I/O.
A write consumes the previous byte, including when a stack wraps around.
Time stamps are assigned after flattening in program order. -/
namespace Uxn.ZK.Proof.Universal

inductive Loc where
  | ram (i : Word)
  | wst (i : Byte)
  | rst (i : Byte)
  | port (i : Byte)
  deriving DecidableEq, Repr

def Loc.code : Loc → Nat
  | .ram i => i.toNat
  | .wst i => 65536 + i.toNat
  | .rst i => 65792 + i.toNat
  | .port i => 66048 + i.toNat

abbrev Store := Loc → Byte

structure Access where
  addr : Loc
  old : Byte
  new : Byte
  deriving DecidableEq, Repr

def Access.apply (a : Access) (m : Store) : Store := Function.update m a.addr a.new

def Consistent (m : Store) : List Access → Prop
  | [] => True
  | a :: xs => m a.addr = a.old ∧ Consistent (a.apply m) xs

abbrev Entry := Access × Nat

def Earlier (p q : Entry) :=
  p.1.addr.code < q.1.addr.code ∨ (p.1.addr = q.1.addr ∧ p.2 < q.2)

def Follows (m : Store) (prev : Option Entry) (q : Entry) : Prop :=
  match prev with
  | none => m q.1.addr = q.1.old
  | some p => Earlier p q ∧
      (if p.1.addr = q.1.addr then p.1.new else m q.1.addr) = q.1.old

def Chain (m : Store) (prev : Option Entry) : List Entry → Prop
  | [] => True
  | q :: qs => Follows m prev q ∧ Chain m (some q) qs

def MemoryLaw (sort : List Access → List Entry) : Prop :=
  (∀ xs, (sort xs).Perm xs.zipIdx) ∧
  (∀ m xs, Consistent m xs → Chain m none (sort xs)) ∧
  (∀ m xs ys, List.Perm ys xs.zipIdx → Chain m none ys → Consistent m xs)

inductive Bus (α : Type) where
  | done (result : α)
  | read (addr : Loc) (next : Byte → Bus α)
  | write (addr : Loc) (value : Byte) (next : Bus α)

namespace Bus

def bind (p : Bus α) (k : α → Bus β) : Bus β :=
  match p with
  | .done x => k x
  | .read a f => .read a (fun b => (f b).bind k)
  | .write a b q => .write a b (q.bind k)

instance : Monad Bus where
  pure := .done
  bind := bind

def run : Bus α → Store → α × Store
  | .done x, m => (x,m)
  | .read a f, m => (f (m a)).run m
  | .write a b q, m => q.run (Function.update m a b)

def record : Bus α → Store → List Access
  | .done _, _ => []
  | .read a f, m => ⟨a,m a,m a⟩ :: (f (m a)).record m
  | .write a b q, m => ⟨a,m a,b⟩ :: q.record (Function.update m a b)

end Bus

structure Regs where
  pc : Word
  wsp : Byte
  rsp : Byte
  vector : Word
  name : Option Word
  length : Word
  deriving DecidableEq, Repr

def regs (f : Interpreter.Frame) : Regs :=
  ⟨f.vm.pc,f.vm.mem.wstk.ptr,f.vm.mem.rstk.ptr,f.consoleVector,f.name,f.length⟩

def store (f : Interpreter.Frame) : Store
  | .ram i => f.vm.mem.ram i
  | .wst i => f.vm.mem.wstk.data i
  | .rst i => f.vm.mem.rstk.data i
  | .port i => f.ports.get i.toFin

structure Retire where
  state : Regs
  brk : Bool
  writes : List Host.Write
  deriving DecidableEq, Repr

def observe (t : Interpreter.Tick) : Retire × Store :=
  (⟨regs t.frame,t.brk,t.writes⟩,store t.frame)

abbrev Cpu := Regs → Bus Retire

def CpuLaw (step : Cpu) : Prop :=
  ∀ f : Interpreter.Frame, (step (regs f)).run (store f) = observe f.tick

def AccessBound (step : Cpu) (limit : Nat) : Prop :=
  ∀ (r : Regs) (m : Store), ((step r).record m).length ≤ limit

end Uxn.ZK.Proof.Universal

import ZKVM.Proof.Universal.Guard
import ZKVM.Proof.Universal.Ledger
import ZKVM.Proof.Universal.HostAdvice
import ZKVM.Proof.Universal.AdjacentAir.Writes.Event

/-! Host transition table. Each alternative names only affine tests
and an affine destination. The guard compiler enforces their disjunction.
All alternatives occur for every ROM. The only public constants here
are the presence of arguments and the claimed exit status. -/
namespace Uxn.ZK.Proof.Universal.Controller
open Cpu Cpu.Air Cpu.SlotRouter AdjacentAir

inductive Arm where
  | hold
  | padding
  | execute
  | resetStop
  | resetStart
  | resume
  | bypass
  | invoke
  | argument
  | separator (status final : Bool)
  | interrupted
  | endOfFile
  | getByte
  | halt
  deriving DecidableEq, Repr

def arms : Vector Arm 17 := #v[.hold,.padding,.execute,.resetStop,.resetStart,.resume,
  .bypass,.invoke,.argument,.separator false false,.separator false true,.separator true false,
  .separator true true,.interrupted,.endOfFile,.getByte,.halt]

theorem listed (a : Arm) : ∃ i, arms.get i = a := by
  have h : a ∈ arms.toList := by
    cases a <;> try decide
    rename_i s t
    cases s <;> cases t <;> decide
  obtain ⟨i,hi,m⟩ := List.getElem_of_mem h
  exact ⟨⟨i,by simpa using hi⟩,by simpa [Vector.get] using m⟩

structure Delta (R : Type) (d : Nat) where
  index : Lane R d
  offset : Lane R d
  vectorZero : R
  newVectorZero : R
  statusZero : R
  payloadZero : R

structure Context (R : Type) (d : Nat) where
  enabled : R
  now : Link R d
  cpu : Cpu.Row R
  device : Signals R
  payload : Lane R 8
  final : R
  delta : Delta R d

structure Result (R : Type) (d : Nat) where
  next : Link R d
  write : Lane R 10
  query : R

variable {R S : Type} {d n : Nat}

def Delta.map (f : R → S) (a : Delta R d) : Delta S d :=
  ⟨f ∘ a.index,f ∘ a.offset,f a.vectorZero,f a.newVectorZero,f a.statusZero,f a.payloadZero⟩

def Context.map (f : R → S) (u : Context R d) : Context S d :=
  ⟨f u.enabled,u.now.map f,u.cpu.map f,u.device.map f,f ∘ u.payload,f u.final,u.delta.map f⟩

def Result.map (f : R → S) (a : Result R d) : Result S d :=
  ⟨a.next.map f,f ∘ a.write,f a.query⟩

def equal [Sub R] (a b : Lane R n) : List R := List.ofFn fun i => a i - b i

theorem equal_iff [AddGroup R] (a b : Lane R n) : Vanish (equal a b) ↔ a = b := by
  rw [equal,vanish_ofFn]
  simp only [sub_eq_zero,funext_iff]

def Result.check [Sub R] (a b : Result R d) :=
  equal (Link.layout.symm a.next) (Link.layout.symm b.next) ++ equal a.write b.write ++
    [a.query - b.query]

theorem Result.check_iff [AddGroup R] (a b : Result R d) : Vanish (a.check b) ↔ a = b := by
  cases a
  cases b
  simp only [check,vanish_append,equal_iff,Equiv.apply_eq_iff_eq,Result.mk.injEq]
  simp [Vanish,and_assoc,sub_eq_zero]

variable [Zero R] [One R]
def silent (s : Link R d) : Result R d := ⟨s,zeros 10,0⟩

namespace Context
variable (u : Context R d)

def retired (p : Phase R d) : Result R d :=
  ⟨⟨u.cpu.final.state,u.now.eof,p⟩,Writes.fromCpu u.cpu.final,0⟩

def send (b kind : Lane R 8) (w : Work R d) : Result R d :=
  ⟨⟨u.now.regs,u.now.eof,Phase.emit b kind w⟩,zeros 10,1⟩

def ending (e : R) : Result R d :=
  silent ⟨u.now.regs,e,Phase.emit (bits R 10#8) (bits R 4#8) Work.finish⟩

def destination (empty : Bool) : Arm → Result R d
  | .hold => silent u.now
  | .padding | .halt => silent Link.ended
  | .execute => u.retired u.now.phase
  | .resetStop => u.retired (Phase.polling Work.finish)
  | .resetStart =>
    u.retired (Phase.polling (if empty then Work.input else Work.argument (zeros d) (zeros d)))
  | .resume => u.retired (Phase.polling u.now.phase.work)
  | .bypass => silent ⟨u.now.regs,u.now.eof,Phase.polling u.now.phase.work⟩
  | .invoke => silent ⟨{u.now.regs with pc := u.now.regs.vector},u.now.eof,Phase.running u.now.phase.work⟩
  | .argument =>
    u.send u.payload (bits R 2#8) (Work.argument u.now.phase.work.index u.delta.offset)
  | .separator _ last =>
    u.send (bits R 10#8) (bits R (if last then 4#8 else 3#8))
      (if last then Work.input else Work.argument u.delta.index (zeros d))
  | .interrupted => u.ending u.now.eof
  | .endOfFile => u.ending 1
  | .getByte => silent ⟨u.now.regs,0,Phase.emit u.payload (bits R 1#8) Work.input⟩

variable [Add R] [Sub R]

def processor :=
  [u.device.evaluating - 1] ++
  equal (Registers.layout.symm u.now.regs) (Registers.layout.symm u.cpu.initial)

def delivering :=
  [u.now.phase.deliver - 1,u.device.delivering - 1] ++
    equal u.now.phase.value u.device.value ++ equal u.now.phase.kind u.device.kind

def polling (which : R) :=
  [u.now.phase.poll - 1,u.device.polling - 1,which - 1]

def requirements (exit : UInt32) (a : Arm) : List R :=
  (match a with | .hold => u.enabled | _ => u.enabled - 1) ::
  match a with
  | .hold => []
  | .padding => [u.now.phase.stopped - 1,u.device.evaluating,u.device.delivering,u.device.polling]
  | .execute => u.processor ++ [u.now.phase.reset + u.now.phase.eval - 1,u.cpu.final.brk]
  | .resetStop => u.processor ++ [u.now.phase.reset - 1,u.cpu.final.brk - 1,u.delta.newVectorZero - 1]
  | .resetStart => u.processor ++ [u.now.phase.reset - 1,u.cpu.final.brk - 1,u.delta.newVectorZero]
  | .resume => u.processor ++ [u.now.phase.eval - 1,u.cpu.final.brk - 1]
  | .bypass => u.delivering ++ [u.delta.vectorZero - 1]
  | .invoke => u.delivering ++ [u.delta.vectorZero]
  | .argument => u.polling u.now.phase.work.arg ++ [u.delta.statusZero - 1,u.delta.payloadZero]
  | .separator status last =>
    u.polling u.now.phase.work.arg ++ [u.final - liftBit last,
      if status then u.delta.statusZero else u.delta.payloadZero - 1]
  | .interrupted => u.polling u.now.phase.work.stdin ++ [u.delta.statusZero]
  | .endOfFile => u.polling u.now.phase.work.stdin ++ [u.delta.statusZero - 1]
  | .getByte => u.polling u.now.phase.work.stdin ++ [u.delta.statusZero - 1,u.now.eof]
  | .halt => u.polling u.now.phase.work.done ++
    if exit.toNat < 128 then equal (fun i : Fin 7 => u.device.status i.castSucc)
      (bits R (BitVec.ofNat 7 exit.toNat)) else [1]

def tests (empty : Bool) (exit : UInt32) (out : Result R d) (a : Arm) :=
  u.requirements exit a ++ out.check (u.destination empty a)

end Context
end Uxn.ZK.Proof.Universal.Controller

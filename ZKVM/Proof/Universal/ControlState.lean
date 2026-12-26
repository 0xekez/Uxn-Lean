import ZKVM.Proof.Universal.Ticks
import ZKVM.Proof.Universal.Cpu.Layout

/-! The link between ticks contains registers and the host continuation.
An inactive link represents an execution which has already halted. Unlike
the initial reset it can only be followed by more inactive links. -/
namespace Uxn.ZK.Proof.Universal.Controller
open Cpu Cpu.Air Cpu.Layout
variable {R S : Type} {d : Nat}

structure Work (R : Type) (d : Nat) where
  arg : R
  stdin : R
  done : R
  index : Lane R d
  offset : Lane R d

structure Phase (R : Type) (d : Nat) where
  reset : R
  eval : R
  deliver : R
  poll : R
  stopped : R
  value : Lane R 8
  kind : Lane R 8
  work : Work R d

structure Link (R : Type) (d : Nat) where
  regs : Registers R
  eof : R
  phase : Phase R d

def zeros [Zero R] (n : Nat) : Lane R n := fun _ => 0

namespace Work

def width (d : Nat) := 1+(1+(1+(d+d)))

def layout : Cpu.Layout R (width d) (Work R d) :=
  (pair scalar (pair scalar (pair scalar (pair (word d) (word d))))).trans
    ⟨fun ⟨a,i,b,j,k⟩ => ⟨a,i,b,j,k⟩,fun t => (t.arg,t.stdin,t.done,t.index,t.offset),
     fun _ => rfl,fun _ => rfl⟩

def map (f : R → S) (w : Work R d) : Work S d :=
  ⟨f w.arg,f w.stdin,f w.done,f ∘ w.index,f ∘ w.offset⟩

variable [Zero R] [One R]

def argument (i j : Lane R d) : Work R d := ⟨1,0,0,i,j⟩
def input : Work R d := ⟨0,1,0,zeros d,zeros d⟩
def finish : Work R d := ⟨0,0,1,zeros d,zeros d⟩

def encode (R : Type) [Zero R] [One R] (d : Nat) : Console.Resume → Work R d
  | .arg i j => argument (bits R (BitVec.ofNat d i)) (bits R (BitVec.ofNat d j))
  | .stdin => input
  | .done => finish

end Work

namespace Phase

def width (d : Nat) := 1+(1+(1+(1+(1+(8+(8+Work.width d))))))

def layout : Cpu.Layout R (width d) (Phase R d) :=
  (pair scalar (pair scalar (pair scalar (pair scalar (pair scalar
    (pair (word 8) (pair (word 8) Work.layout))))))).trans
      ⟨fun ⟨a,b,c,e,g,v,k,w⟩ => ⟨a,b,c,e,g,v,k,w⟩,
       fun t => (t.reset,t.eval,t.deliver,t.poll,t.stopped,t.value,t.kind,t.work),
       fun _ => rfl,fun _ => rfl⟩

def map (f : R → S) (p : Phase R d) : Phase S d :=
  ⟨f p.reset,f p.eval,f p.deliver,f p.poll,f p.stopped,f ∘ p.value,f ∘ p.kind,p.work.map f⟩

variable [Zero R] [One R]

def start : Phase R d := ⟨1,0,0,0,0,zeros 8,zeros 8,Work.finish⟩
def running (w : Work R d) : Phase R d := ⟨0,1,0,0,0,zeros 8,zeros 8,w⟩
def emit (b k : Lane R 8) (w : Work R d) : Phase R d := ⟨0,0,1,0,0,b,k,w⟩
def polling (w : Work R d) : Phase R d := ⟨0,0,0,1,0,zeros 8,zeros 8,w⟩
def idle : Phase R d := ⟨0,0,0,0,1,zeros 8,zeros 8,Work.finish⟩

def encode (R : Type) [Zero R] [One R] (d : Nat) : Console.Mode → Phase R d
  | .reset => start
  | .eval w => running (Work.encode R d w)
  | .deliver b k w => emit (bits R b) (bits R k) (Work.encode R d w)
  | .poll w => polling (Work.encode R d w)

end Phase

abbrev Status := Option (Console.State × Bool)

namespace Link

def width (d : Nat) := 81+(1+Phase.width d)

theorem size (d : Nat) : width d = 106+2*d := by
  unfold width Phase.width Work.width
  omega

def layout : Cpu.Layout R (width d) (Link R d) :=
  (pair Registers.layout (pair scalar Phase.layout)).trans
    ⟨fun ⟨r,e,p⟩ => ⟨r,e,p⟩,fun t => (t.regs,t.eof,t.phase),fun _ => rfl,fun _ => rfl⟩

def map (f : R → S) (s : Link R d) : Link S d :=
  ⟨s.regs.map f,f s.eof,s.phase.map f⟩

theorem map_layout (f : R → S) (a : Lane R (width d)) :
    (layout a).map f = layout (f ∘ a) := rfl

theorem layout_map (f : R → S) (s : Link R d) :
    layout.symm (s.map f) = f ∘ layout.symm s := by
  apply layout.injective
  rw [Equiv.apply_symm_apply,← map_layout,Equiv.apply_symm_apply]

def ended [Zero R] [One R] : Link R d :=
  ⟨Registers.layout (zeros 81),0,Phase.idle⟩

def encode (R : Type) [Zero R] [One R] (d : Nat) : Status → Link R d
  | none => ended
  | some (s,e) => ⟨Registers.encode R s.regs,liftBit e,Phase.encode R d s.mode⟩

theorem stopped_iff [Zero R] [One R] [NeZero (1 : R)] (s : Status) :
    (encode R d s).phase.stopped = 1 ↔ s = none := by
  rcases s with _|⟨⟨r,_|_|⟨_,_,_⟩|_⟩,_⟩ <;> simp [encode,ended,Phase.encode,
    Phase.idle,Phase.start,Phase.running,Phase.emit,Phase.polling]

end Link
end Uxn.ZK.Proof.Universal.Controller

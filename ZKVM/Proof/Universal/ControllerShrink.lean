import ZKVM.Proof.Universal.Table
import ZKVM.Proof.Universal.Cpu.WitnessMap

/-! Only the two argument cursors and their carry chains depend on
the clock width. Delete these lanes before constructing the word
kept by the finite control of the trace producer. -/
namespace Uxn.ZK.Proof.Universal.Controller.Compact
open Cpu.Air Cpu.PageUnit Proximity
variable {R : Type} {d : Nat}

def work (p : Work R d) : Work R 0 :=
  ⟨p.arg,p.stdin,p.done,p.index ∘ Fin.elim0,p.offset ∘ Fin.elim0⟩

def phase (p : Phase R d) : Phase R 0 :=
  ⟨p.reset,p.eval,p.deliver,p.poll,p.stopped,p.value,p.kind,work p.work⟩

def link (p : Link R d) : Link R 0 :=
  ⟨p.regs,p.eof,phase p.phase⟩

def output (p : Result R d) : Result R 0 :=
  ⟨link p.next,p.write,p.query⟩

def delta (p : Delta R d) : Delta R 0 :=
  ⟨p.index ∘ Fin.elim0,p.offset ∘ Fin.elim0,p.vectorZero,p.newVectorZero,
    p.statusZero,p.payloadZero⟩

def context (u : Context R d) : Context R 0 :=
  ⟨u.enabled,link u.now,u.cpu,u.device,u.payload,u.final,delta u.delta⟩

def advice (w : Advice R d) : Advice R 0 :=
  ⟨w.index ∘ Fin.elim0,w.offset ∘ Fin.elim0,w.vector,w.newVector,w.status,w.payload⟩

def strip (w : HostCols R d) : HostCols R 0 :=
  ⟨w.enabled,link w.now,w.payload,w.final,advice w.advice,w.weights,output w.out⟩

theorem empty (p q : Lane R 0) : p = q := funext fun i => Fin.elim0 i

theorem destination [One R] [Zero R] (u : Context R d) (b : Bool) (a : Arm) :
    output (u.destination b a) = (context u).destination b a := by
  cases a <;> try rfl
  · cases b <;> rfl
  · rename_i _ last
    cases last <;> rfl

theorem work_encode [One R] [Zero R] (k : Console.Resume) :
    work (Work.encode R d k) = Work.encode R 0 k := by
  cases k with
  | arg i j => exact congrArg₂ Work.argument (empty _ _) (empty _ _)
  | _ => rfl

theorem phase_encode [One R] [Zero R] (m : Console.Mode) :
    phase (Phase.encode R d m) = Phase.encode R 0 m := by
  cases m with
  | reset => rfl
  | eval k => exact congrArg Phase.running (work_encode k)
  | deliver b k t => exact congrArg (Phase.emit _ _) (work_encode t)
  | poll k => exact congrArg Phase.polling (work_encode k)

theorem link_encode [One R] [Zero R] (s : Status) :
    link (Link.encode R d s) = Link.encode R 0 s := by
  rcases s with _|⟨⟨r,m⟩,e⟩
  · rfl
  · exact congrArg (Link.mk _ _) (phase_encode m)

theorem context_typed [Field R] (en : Bool) (s : Status) (a : Data) (b : Console.Cell) :
    context (typed R d en s a b) = typed R 0 en s a b := by
  simp only [typed,context,link_encode,delta,Context.mk.injEq,Delta.mk.injEq,true_and,and_true]
  exact ⟨empty _ _,empty _ _⟩

def model (f : Binary) (d : Nat) (noArgs en : Bool) (s : Status) (a : Data) (b : Console.Cell)
    (arm : Arm) : HostCols f.K d :=
  HostCols.honest f d en s a b ((typed f.K d en s a b).destination noArgs arm) arm

theorem adviceFor (f : Binary) (s : Status) (a : Data) (b : Console.Cell) :
    advice (HostCols.adviceFor f s a b d) = HostCols.adviceFor f s a b 0 := by
  simp only [HostCols.adviceFor,Advice.honest,advice,Advice.mk.injEq,and_true]
  exact ⟨empty _ _,empty _ _⟩

theorem smaller (f : Binary) (noArgs en : Bool) (s : Status) (a : Data) (b : Console.Cell)
    (arm : Arm) :
    strip (model f d noArgs en s a b arm) = model f 0 noArgs en s a b arm := by
  simp only [model,HostCols.honest,strip,destination,context_typed,adviceFor,link_encode]

end Uxn.ZK.Proof.Universal.Controller.Compact

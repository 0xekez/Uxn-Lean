import ZKVM.Proof.Universal.Trace

/-!
Generate the chronological witness by evaluating each bus program once.
Only addresses that have been written need storage beyond the initial
image. The update table is threaded linearly through both tail calls.
-/
namespace Uxn.ZK.Proof.Universal

namespace Trace

structure Overlay where
  base : Store
  writes : Std.HashMap Nat Byte := {}

def Overlay.read (m : Overlay) (a : Loc) : Byte :=
  match m.writes[a.code]? with
  | some b => b
  | none => m.base a

def Overlay.put (m : Overlay) (a : Loc) (b : Byte) : Overlay :=
  { m with writes := m.writes.insert a.code b }

theorem Overlay.read_put (m : Overlay) (a : Loc) (b : Byte) :
    (m.put a b).read = Function.update m.read a b := by
  funext x
  by_cases eq : a = x
  · subst x
    simp [put,read]
  · have ne := Loc.code_injective.ne eq
    simp [put,read,Std.HashMap.getElem?_insert,ne,Function.update_of_ne (Ne.symm eq)]

theorem Overlay.read_empty (m : Store) : (Overlay.mk m {}).read = m := by
  funext x
  simp [read]

/-- Accumulate the accesses in reverse until the bus transaction ends. -/
def issue : Bus α → Overlay → List Access → α × Overlay × List Access
  | .done x, m, acc => (x,m,acc.reverse)
  | .read a k, m, acc =>
    let b := m.read a
    issue (k b) m (⟨a,b,b⟩ :: acc)
  | .write a b q, m, acc =>
    let old := m.read a
    issue q (m.put a b) (⟨a,old,b⟩ :: acc)

theorem issue_eq (p : Bus α) (m : Overlay) (acc : List Access) :
    let t := issue p m acc
    t.1 = (p.run m.read).1 ∧ t.2.1.read = (p.run m.read).2 ∧
      t.2.2 = acc.reverse ++ p.record m.read := by
  induction p generalizing m acc with
  | done => simp [issue,Bus.run,Bus.record]
  | read a k ih =>
    simpa [issue,Bus.run,Bus.record] using
      ih (m.read a) m (⟨a,m.read a,m.read a⟩ :: acc)
  | write a b q ih =>
    simpa [issue,Bus.run,Bus.record,Overlay.read_put] using
      ih (m.put a b) (⟨a,m.read a,b⟩ :: acc)

def collect (cpu : Cpu) : Nat → Control → Overlay → Stdin → List Sample → List Sample
  | 0, _, _, _, acc => acc.reverse
  | n+1, q, m, w, acc =>
    let t := issue (host cpu q) m []
    match t.1 with
    | .stop _ => (⟨t.2.2,none⟩ :: acc).reverse
    | .move next _ => collect cpu n next t.2.1 w (⟨t.2.2,none⟩ :: acc)
    | .input r => collect cpu n (afterRead r w.head?) t.2.1 w.tail (⟨t.2.2,w.head?⟩ :: acc)

theorem collect_eq (cpu : Cpu) (n : Nat) (q : Control) (m : Overlay)
    (w : Stdin) (acc : List Sample) :
    collect cpu n q m w acc = acc.reverse ++ record cpu n q m.read w := by
  induction n generalizing q m w acc with
  | zero => simp [collect,record]
  | succ n ih =>
    obtain ⟨out,mem,log⟩ := issue_eq (host cpu q) m []
    rw [collect,record]
    simp only [out,log,List.reverse_nil,List.nil_append]
    cases ((host cpu q).run m.read).1 <;> simp [ih,mem]

end Trace

def recordFast (cpu : Cpu) (x : PublicInput) (w : Stdin) : List Sample :=
  let f := Interpreter.Frame.capture (Host.initialState x.rom x.args)
  Trace.collect cpu x.steps ⟨regs f,.evaluating (.arguments x.args)⟩ {base := store f} w []

theorem recordFast_eq (cpu : Cpu) (x : PublicInput) (w : Stdin) :
    recordFast cpu x w = record cpu x.steps (start x) (initial x) w := by
  rw [recordFast,Trace.collect_eq,Trace.Overlay.read_empty]
  rfl

def traceFast (cpu : Cpu) (x : PublicInput) (w : Stdin) : Trace :=
  let rows := recordFast cpu x w
  ⟨rows,sort (traffic rows)⟩

@[csimp] theorem trace_eq : @trace = @traceFast := by
  funext cpu x w
  rw [traceFast,recordFast_eq]
  rfl

end Uxn.ZK.Proof.Universal

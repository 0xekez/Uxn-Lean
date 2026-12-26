import ZKVM.Proof.Universal.Local

/-! The first row begins at reset. Argument bytes and console delivery
occupy ordinary rows. The last row observes the exit port. -/
namespace Uxn.ZK.Proof.Universal
open Host

structure Control where
  state : Regs
  phase : Host.Control

inductive Effect where
  | stop (code : UInt32)
  | move (next : Control) (writes : List Host.Write)
  | input (state : Regs)

def start (x : PublicInput) : Control :=
  ⟨regs (Interpreter.Frame.capture (initialState x.rom x.args)), .evaluating (.arguments x.args)⟩

def initial (x : PublicInput) := store (Interpreter.Frame.capture (initialState x.rom x.args))

def afterRead (r : Regs) : Option UInt8 → Control
  | none => ⟨r,.delivering 10 4 .done⟩
  | some b => ⟨r,.delivering b.toBitVec 1 .input⟩

def resume (r : Regs) : ReturnTo → Console
  | .arguments args => if r.vector == 0 then .done else .arguments args
  | .console work => work

def retire (k : ReturnTo) (t : Retire) : Effect :=
  .move ⟨t.state, if t.brk then .console (resume t.state k) else .evaluating k⟩ t.writes

def host (cpu : Cpu) (q : Control) : Bus Effect :=
  let r := q.state
  match q.phase with
  | .evaluating k => (cpu r).bind (fun t => .done (retire k t))
  | .delivering b k after =>
    .write (.port Port.Console.read) b (.write (.port Port.Console.type) k (.done
      (.move (if r.vector == 0 then ⟨r,.console after⟩ else
        ⟨{r with pc := r.vector},.evaluating (.console after)⟩) [])))
  | .console mode => .read (.port Port.System.state) fun status => .done <|
    match mode with
    | .argument bytes args =>
      let sep := Host.Control.delivering 10 (if args.isEmpty then 4 else 3) (.arguments args)
      .move ⟨r,match bytes with
        | [] => sep
        | b :: bs => if status == 0 && b != 0 then
            .delivering b.toBitVec 2 (.argument bs args) else sep⟩ []
    | .input => if status != 0 then .move (afterRead r none) [] else .input r
    | .done => .stop ((status &&& 0x7f).toNat.toUInt32)

/-- Reconstruction for the refinement proof. No row contains a copy of RAM. -/
def frame (r : Regs) (m : Store) : Interpreter.Frame :=
  ⟨⟨r.pc,⟨m ∘ Loc.ram,⟨m ∘ Loc.wst,r.wsp⟩,⟨m ∘ Loc.rst,r.rsp⟩⟩⟩,
    Vector.ofFn (fun i => m (.port (.ofFin i))),r.vector,r.name,r.length⟩

def state (q : Control) (m : Store) := (frame q.state m).restore q.phase

@[simp] theorem frame_store (f : Interpreter.Frame) : frame (regs f) (store f) = f := by
  change Interpreter.Frame.mk f.vm (Vector.ofFn fun i => f.ports[i.val]) _ _ _ = f
  rw [Vector.ofFn_getElem]; rfl

@[simp] theorem store_frame (r : Regs) (m : Store) : store (frame r m) = m := by
  funext a
  cases a with
  | port i =>
    change (Vector.ofFn fun j : Fin 256 => m (.port (.ofFin j)))[i.toNat] = _
    rw [Vector.getElem_ofFn]; rfl
  | _ => rfl

theorem state_start (x : PublicInput) : state (start x) (initial x) = initialState x.rom x.args := by
  unfold state start initial
  simp only [frame_store]
  rfl

theorem port_read (r : Regs) (h : Host.Control) (m : Store) (i : Byte) :
    (state ⟨r,h⟩ m).read i = m (.port i) := congrFun (store_frame r m) (.port i)

theorem state_vector (r : Regs) (h : Host.Control) (m : Store) :
    (state ⟨r,h⟩ m).consoleVector = r.vector := rfl

theorem port_write (r : Regs) (h : Host.Control) (m : Store) (i b : Byte) :
    (state ⟨r,h⟩ m).write i b = state ⟨r,h⟩ (Function.update m (.port i) b) := by
  let t := Function.update m (Loc.port i) b
  have port : ((frame r m).ports.set i.toNat b i.isLt) = (frame r t).ports := by
    apply Vector.ext
    intro j hj
    simp only [frame,Vector.getElem_set,Vector.getElem_ofFn]
    split
    · next e => subst j; exact (Function.update_self (Loc.port i) b m).symm
    · next h =>
      apply Eq.symm
      apply Function.update_of_ne
      intro eq
      exact h (congrArg BitVec.toNat (Loc.port.inj eq)).symm
  simp only [state,Interpreter.Frame.restore,Host.State.write,port]
  rfl

def Continues (n : Nat) (w : Stdin) (y : PublicOutput) (m : Store) : Effect → Prop
  | .stop c => y.writes = [] ∧ y.exitCode = c
  | .move q ws => ∃ rest, y.writes = ws ++ rest ∧ Finishes n (state q m) w ⟨rest,y.exitCode⟩
  | .input r => Finishes n (state (afterRead r w.head?) m) w.tail y

theorem reduction {cpu : Cpu} (ok : CpuLaw cpu) (n : Nat) (q : Control)
    (m : Store) (w : Stdin) (y : PublicOutput) :
    Finishes (n+1) (state q m) w y ↔
      let p := (host cpu q).run m
      Continues n w y p.2 p.1 := by
  obtain ⟨r,h⟩ := q
  obtain ⟨ws,c⟩ := y
  cases h with
  | evaluating k =>
    have eq := ok (frame r m)
    rw [store_frame] at eq
    change (cpu r).run m = _ at eq
    simp only [host,Bus.run_then,eq,observe,Bus.run,retire,Continues,state,frame_store]
    rw [Interpreter.one]
    cases k <;> rfl
  | delivering b k after =>
    have ctrl : (state ⟨r,.delivering b k after⟩ m).control = .delivering b k after := rfl
    cases hv : (r.vector == 0) <;>
      simp only [Finishes,Host.State.next,ctrl,port_write,state_vector,host,Bus.run,Continues,
        List.nil_append,exists_eq_left',hv,Bool.false_eq_true,if_false,if_true] <;> rfl
  | console a =>
    have ctrl : (state ⟨r,.console a⟩ m).control = .console a := rfl
    cases a with
    | done => simp only [Finishes,Host.State.next,ctrl,Host.State.exitCode,port_read,host,
        Bus.run,Continues]
    | argument bs args =>
      simp only [Finishes,Host.State.next,ctrl,port_read,host,Bus.run,Continues,
        List.nil_append,exists_eq_left']
      cases bs <;> rfl
    | input =>
      cases hs : (m (.port Port.System.state) != 0) <;>
        simp only [Finishes,Host.State.next,ctrl,port_read,host,Bus.run,hs,Bool.false_eq_true,
          if_false,if_true,Continues,List.nil_append,exists_eq_left'] <;> cases w <;> rfl

end Uxn.ZK.Proof.Universal

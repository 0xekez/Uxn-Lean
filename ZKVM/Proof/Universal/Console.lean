import ZKVM.Proof.Universal.Execution

/-! Replace the host's list-valued continuations with a finite control
state and two cursors. One query supplies the next UTF-8 byte and the
end-of-arguments flag. Status and NUL both skip the rest of the current
argument, even if its console vector changes during delivery. -/
namespace Uxn.ZK.Proof.Universal.Console
open Host

structure Cell where
  value : UInt8
  final : Bool
  deriving DecidableEq, Inhabited

inductive Resume where
  | arg (index pos : Nat)
  | stdin
  | done

inductive Mode where
  | reset
  | eval (next : Resume)
  | deliver (value kind : Byte) (next : Resume)
  | poll (next : Resume)

structure State where
  regs : Regs
  mode : Mode

inductive Result where
  | stop (code : UInt32)
  | move (next : State) (writes : List Write)
  | input (state : Regs)

def initial (x : PublicInput) : State := ⟨(start x).state,.reset⟩

def first (empty : Bool) (i : Nat) : Resume := if empty then .stdin else .arg i 0

def current (args : List String) (i : Nat) :=
  (args[i]?.getD "").toUTF8.data.toList

def lookup (args : List String) (i j : Nat) : Cell :=
  ⟨(current args i)[j]?.getD 0,(args.drop (i+1)).isEmpty⟩

def Resume.expand (args : List String) : Resume → Host.Console
  | .arg i j => .argument ((current args i).drop j) (args.drop (i+1))
  | .stdin => .input
  | .done => .done

def Mode.expand (args : List String) : Mode → Host.Control
  | .reset => .evaluating (.arguments args)
  | .eval next => .evaluating (.console (next.expand args))
  | .deliver b k next => .delivering b k (next.expand args)
  | .poll next => .console (next.expand args)

def State.expand (args : List String) (s : State) : Universal.Control :=
  ⟨s.regs,s.mode.expand args⟩

def Result.expand (args : List String) : Result → Effect
  | .stop c => .stop c
  | .move s ws => .move (s.expand args) ws
  | .input r => .input r

theorem first_eq (args : List String) (i : Nat) :
    (first (args.drop i).isEmpty i).expand args = Host.Console.arguments (args.drop i) := by
  have head : args[i]? = (args.drop i).head? := by simp
  cases h : args.drop i with
  | nil => rfl
  | cons a rest =>
    have tail := congrArg List.tail h
    simp only [List.tail_drop,List.tail_cons] at tail
    simp [first,Resume.expand,Host.Console.arguments,current,head,h,tail]

def read (r : Regs) : Option UInt8 → State
  | some b => ⟨r,.deliver b.toBitVec 1 .stdin⟩
  | none => ⟨r,.deliver 10 4 .done⟩

def argument (i j : Nat) (cell : Cell) (status : Byte) : Mode :=
  if status == 0 && cell.value != 0 then
    .deliver cell.value.toBitVec 2 (.arg i (j+1))
  else .deliver 10 (if cell.final then 4 else 3) (first cell.final (i+1))

def finish (t : Retire) (next : Resume) : Result :=
  .move ⟨t.state, if t.brk then .poll next else .eval next⟩ t.writes

def reset (empty : Bool) (t : Retire) : Result :=
  if t.brk then .move ⟨t.state,.poll (if t.state.vector == 0 then .done else first empty 0)⟩ t.writes
  else .move ⟨t.state,.reset⟩ t.writes

def deliver (r : Regs) (next : Resume) : Result :=
  .move (if r.vector == 0 then ⟨r,.poll next⟩ else ⟨{r with pc := r.vector},.eval next⟩) []

def poll (get : Nat → Nat → Cell) (r : Regs) (status : Byte) : Resume → Result
  | .arg i j => .move ⟨r,argument i j (get i j) status⟩ []
  | .stdin => if status != 0 then .move (read r none) [] else .input r
  | .done => .stop ((status &&& 0x7f).toNat.toUInt32)

def step (cpu : Cpu) (empty : Bool) (get : Nat → Nat → Cell) (s : State) : Bus Result :=
  match s.mode with
  | .reset => (cpu s.regs).bind fun t => .done (reset empty t)
  | .eval next => (cpu s.regs).bind fun t => .done (finish t next)
  | .deliver b k next =>
    .write (.port Port.Console.read) b (.write (.port Port.Console.type) k (.done (deliver s.regs next)))
  | .poll next => .read (.port Port.System.state) fun status => .done (poll get s.regs status next)


theorem argument_eq (args : List String) (i j : Nat) (status : Byte) :
    (argument i j (lookup args i j) status).expand args =
      let rest := args.drop (i+1)
      let sep := Host.Control.delivering 10 (if rest.isEmpty then 4 else 3) (.arguments rest)
      match (current args i).drop j with
      | [] => sep
      | b::bs => if status == 0 && b != 0 then
          .delivering b.toBitVec 2 (.argument bs rest) else sep := by
  have head : (current args i)[j]? = ((current args i).drop j).head? := by simp
  cases h : (current args i).drop j with
  | nil => simp [argument,lookup,head,h,Mode.expand,first_eq]
  | cons b bs =>
    have tail := congrArg List.tail h
    simp only [List.tail_drop,List.tail_cons] at tail
    simp only [argument,lookup,head,h,List.head?_cons,Option.getD_some]
    split
    · simp [Mode.expand,Resume.expand,tail]
    · simp [Mode.expand,first_eq]

theorem read_eq (args : List String) (r : Regs) (b : Option UInt8) :
    (read r b).expand args = afterRead r b := by cases b <;> rfl

theorem reset_eq (args : List String) (t : Retire) :
    (reset args.isEmpty t).expand args = retire (.arguments args) t := by
  have eq := first_eq args 0
  rw [List.drop_zero] at eq
  simp only [reset,retire,resume]
  split
  · split
    · rfl
    · simp only [Result.expand,State.expand,Mode.expand,eq]
  · rfl

theorem finish_eq (args : List String) (t : Retire) (next : Resume) :
    (finish t next).expand args = retire (.console (next.expand args)) t := by
  unfold finish retire
  split <;> rfl

private theorem bind_map (p : Bus α) (f : α → β) (g : β → γ) :
    (p.bind (fun x => .done (f x))).bind (fun y => .done (g y)) =
      p.bind (fun x => .done (g (f x))) := by
  induction p with
  | done => rfl
  | read _ _ ih => simp [Bus.bind,ih]
  | write _ _ _ ih => simp [Bus.bind,ih]

theorem step_eq (cpu : Cpu) (args : List String) (s : State) :
    (step cpu args.isEmpty (lookup args) s).bind (fun e => .done (e.expand args)) =
    host cpu (s.expand args) := by
  rcases s with ⟨r,_|next|⟨b,k,next⟩|next⟩
  · simp only [step,bind_map,reset_eq]; rfl
  · simp only [step,bind_map,finish_eq]; rfl
  · simp only [step,deliver,host,State.expand,Mode.expand,Bus.bind]
    simp [Result.expand,State.expand]
    split <;> rfl
  · simp only [step,host,State.expand,Mode.expand,Bus.bind]
    congr 1
    funext status
    cases next with
    | done => rfl
    | stdin => simp only [poll,Resume.expand]; split <;> rfl
    | arg i j =>
      simp only [poll,Result.expand,State.expand,argument_eq,Resume.expand]
      cases (current args i).drop j <;> rfl

end Uxn.ZK.Proof.Universal.Console

import ZKVM.Proof.Universal.ControllerFinite

/-! One transducer transition mirrors a console action. Pending
argument bytes are discarded up to the sentinel after interruption
or an embedded NUL. No other input is consumed during evaluation. -/
namespace Uxn.ZK.Proof.Universal.Controller.Capture
open Console

def value (a : Item) : Cell := ⟨a.2.getD 0,a.1⟩

def Visible (args : List String) (a : Item) : Console.Mode → Prop
  | .poll (.arg i j) => value a = lookup args i j
  | _ => True

def eraseResult : Console.Result → Console.Result
  | .move s w => .move (erase s) w
  | r => r

def localOp (quiet : Bool) (a : Item) (s : Console.State) :=
  Console.step cpu quiet (fun _ _ => value a) (erase s)

private theorem poll {a : Item} {args : List String} (r : Regs) (status : Byte)
    (k : Resume) (vis : Visible args a (.poll k)) :
    eraseResult (Console.poll (fun _ _ => value a) r status (resume (kind k))) =
      eraseResult (Console.poll (lookup args) r status k) := by
  cases k with
  | done => rfl
  | stdin => simp only [resume,kind,Console.poll]
  | arg i j =>
    change value a = lookup args i j at vis
    simp only [resume,kind,Console.poll,argument,vis]
    split
    · rfl
    · cases (lookup args i j).final <;> simp [Console.first,eraseResult,erase,mode,tagOf,kind,resume]

theorem local_op (args : List String) (m : Store) (s : Console.State) (a : Item)
    (vis : Visible args a s.mode) :
    let p := localOp args.isEmpty a s
    let q := action args s
    p.record m = q.record m ∧ (p.run m).2 = (q.run m).2 ∧
      eraseResult (p.run m).1 = eraseResult (q.run m).1 := by
  rcases s with ⟨r,_|k|⟨v,t,k⟩|k⟩
  · refine ⟨rfl,rfl,rfl⟩
  · simp only [localOp,action,Console.step,erase,mode,tagOf,Bus.record_then,Bus.run_then,Bus.run]
    refine ⟨trivial,trivial,?_⟩
    unfold Console.finish
    split <;> cases k <;> rfl
  · simp only [localOp,action,Console.step,erase,mode,tagOf,Bus.record,Bus.run]
    refine ⟨trivial,trivial,?_⟩
    unfold Console.deliver
    split <;> cases k <;> rfl
  · simp only [localOp,action,Console.step,erase,mode,tagOf,Bus.record,Bus.run]
    exact ⟨trivial,trivial,poll _ _ _ vis⟩

def token (a : Item) : Console.Result → Option UInt8
  | .input _ => a.2
  | _ => none

def observes (a : Item) (tok : Option UInt8) : Console.Mode → Cell
  | .poll (.arg ..) => value a
  | _ => ⟨tok.getD 0,false⟩

def take : Console.Mode → Bool
  | .poll _ => true
  | _ => false

def skipping (m : Store) (a : Item) : Console.Mode → Bool
  | .poll (.arg ..) => a.2.isSome && !(m (.port Host.Port.System.state) == 0 && (value a).value != 0)
  | _ => false

def complete (quiet eof skip : Bool) (m : Store) (a : Item) : Console.Result → Control
  | .stop _ => none
  | .move s _ => pack m s quiet eof skip
  | .input r => pack m (Console.read r a.2) quiet a.2.isNone false

def step : Control → Item → Move Control
  | none,_ => ⟨none,true,[]⟩
  | some (f,q,e,true,t),a => ⟨some (f,q,e,a.2.isSome,t),true,[]⟩
  | some (f,q,e,false,t),a =>
    let s : Console.State := ⟨regs f,mode t⟩
    let m := store f
    let p := Console.step cpu q (fun _ _ => value a) s
    let u := p.run m
    let tok := token a (eraseResult u.1)
    ⟨complete q e (skipping m a s.mode) u.2 a (eraseResult u.1),take s.mode,
      [print q s e (p.record m) tok (observes a tok s.mode)]⟩

end Uxn.ZK.Proof.Universal.Controller.Capture

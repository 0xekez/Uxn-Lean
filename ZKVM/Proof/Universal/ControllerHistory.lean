import ZKVM.Proof.Universal.ControllerStep

/-! This indexed history
retains the remaining stdin so a request reads exactly its head.
Unused private bytes are left unread after the stop tick. -/
namespace Uxn.ZK.Proof.Universal.Controller.Capture
open Console

def event (args : List String) (m : Store) (s : Console.State) (eof : Bool)
    (tok : Option UInt8) (r : Console.Result) : Tick :=
  ⟨s,eof,⟨(action args s).record m,tok⟩,r⟩

inductive History (args : List String) : Store → Console.State → Bool → Stdin → List Tick → Prop
  | stop (eq : (action args s).run m = (.stop c,t)) :
      History args m s eof w [event args m s eof none (.stop c)]
  | move (eq : (action args s).run m = (.move u out,t))
      (next : History args t u eof w xs) :
      History args m s eof w (event args m s eof none (.move u out) :: xs)
  | read (eq : (action args s).run m = (.input r,t))
      (next : History args t (Console.read r w.head?) w.head?.isNone w.tail xs) :
      History args m s eof w (event args m s eof w.head? (.input r) :: xs)

theorem history (args : List String) (n : Nat) (m : Store) (s : Console.State)
    (eof : Bool) (w : Stdin) (y : PublicOutput)
    (run : Finishes n (Universal.state (s.expand args) m) w y) :
    History args m s eof w (ticks args s eof
      (Universal.record cpu n (s.expand args) m w)) := by
  induction n generalizing m s eof w y with
  | zero => cases (show False from run)
  | succ n ih =>
    rw [reduction cpu_correct,← step_eq,Bus.run_then,Bus.run] at run
    rw [Universal.record,← step_eq,Bus.run_then,Bus.run,Bus.record_then]
    let p := action args s
    generalize eq : (Console.step cpu args.isEmpty (lookup args) s).run m = val at run ⊢
    have hit : (p.run m) = val := eq
    have honest := (p.recorded m).supply_eq
    rw [hit] at honest
    rcases val with ⟨(_|⟨u,out⟩|r),t⟩
    · simp only [Result.expand,ticks]
      rw [show (action args s).supply ((Console.step cpu args.isEmpty (lookup args) s).record m)
        = _ from honest]
      exact .stop hit
    · rcases y with ⟨ws,code⟩
      obtain ⟨rest,_,tail⟩ := run
      simp only [Result.expand,ticks]
      rw [show (action args s).supply ((Console.step cpu args.isEmpty (lookup args) s).record m)
        = _ from honest]
      exact .move hit (ih t u eof w ⟨rest,code⟩ tail)
    · simp only [Result.expand,ticks]
      rw [show (action args s).supply ((Console.step cpu args.isEmpty (lookup args) s).record m)
        = _ from honest,← read_eq args]
      change Finishes n (Universal.state (afterRead r w.head?) t) w.tail y at run
      rw [← read_eq args] at run
      exact .read hit (ih _ _ _ _ _ run)

theorem first (r : Run) :
    History r.input.args (initial r.input) (Console.initial r.input) false r.stdin
      (Film r.input (trace cpu r.input r.stdin).rows) := by
  apply history _ _ _ _ _ _ r.output
  change Finishes _ (Universal.state (start r.input) (Universal.initial r.input)) _ _
  rw [state_start]
  exact r.finished.2

end Uxn.ZK.Proof.Universal.Controller.Capture

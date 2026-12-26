import ZKVM.Proof.Universal.ControllerReceive

/-! A trace with a valid terminal poll yields exactly the sequence
of page records emitted by the finite transducer. -/
namespace Uxn.ZK.Proof.Universal.Controller.Capture
open Console

variable {x : PublicInput} {s u : Console.State} {m t : Store} {eof : Bool}
    {w : Stdin} {ys : List Tick} {ws : List Host.Write} {c : UInt32} {q : Regs}

private theorem stopped (eq : (action x.args s).run m = (.stop c,t)) :
    All x s m eof w [event x.args m s eof none (.stop c)] := by
  have p : s.mode = .poll .done := by
    rcases s with ⟨r,_|k|⟨v,b,k⟩|⟨⟨i,j⟩|_|_⟩⟩
    all_goals try rfl
    all_goals (simp only [action,Console.step,Bus.run_then,Bus.run,Console.poll,Console.finish,
           Console.reset,Console.deliver] at eq; (try split_ifs at eq) <;> cases eq)
  intro bs cur
  obtain ⟨a,bs,rfl⟩ := List.exists_cons_of_ne_nil cur.1
  refine external (s := s) (m := m) (r := .stop c) (ys := []) (x := x) (eof := eof) a (by rw [p]; rfl)
    (by rw [p]; trivial) eq ?_
  exact Runs.idle (step := step) (q := none) (fun _ => rfl) _

private theorem reading (eq : (action x.args s).run m = (.input q,t))
    (next : All x (Console.read q w.head?) t w.head?.isNone w.tail ys) :
    All x s m eof w (event x.args m s eof w.head? (.input q) :: ys) := by
  have p : s.mode = .poll .stdin := by
    rcases s with ⟨r,_|k|⟨v,b,k⟩|⟨⟨i,j⟩|_|_⟩⟩
    all_goals try rfl
    all_goals (simp only [action,Console.step,Bus.run_then,Bus.run,Console.poll,Console.finish,
           Console.reset,Console.deliver] at eq; (try split_ifs at eq) <;> cases eq)
  intro bs cur
  have e : bs = stdin w := by
    have h := cur.2
    rw [p] at h
    exact h
  rw [e,head_token]
  refine external (s := s) (m := m) (r := .input q) (ys := ys) (x := x) (eof := eof) (false,w.head?) (by rw [p]; rfl)
    (by rw [p]; trivial) eq ?_
  exact next _ (read_ready _ _ _)

set_option maxHeartbeats 900000 in
private theorem moving (eq : (action x.args s).run m = (.move u ws,t))
    (next : All x u t eof w ys) :
    All x s m eof w (event x.args m s eof none (.move u ws) :: ys) := by
  have hit := eq
  rcases s with ⟨r,_|k|⟨v,b,k⟩|⟨⟨i,j⟩|_|_⟩⟩
  · intro bs cur
    simp only [action,Console.step,Bus.run_then,Bus.run] at hit
    exact internal rfl cur.1 eq (next bs (reset_ready _ _ _ r _ (congrArg Prod.fst hit) cur))
  · intro bs cur
    simp only [action,Console.step,Bus.run_then,Bus.run] at hit
    exact internal rfl cur.1 eq (next bs (finish_ready _ _ _ r _ k (congrArg Prod.fst hit) cur))
  · intro bs cur
    simp only [action,Console.step,Bus.run] at hit
    exact internal rfl cur.1 eq (next bs (deliver_ready _ _ _ r k _ _ (congrArg Prod.fst hit) cur))
  · simp only [action,Console.step,Bus.run,Console.poll] at hit
    cases hit
    exact argument x r m eof i j w ys next
  · simp only [action,Console.step,Bus.run,Console.poll] at hit
    split at hit <;> cases hit
    intro bs cur
    have e : bs = stdin w := cur.2
    rw [e,head_token]
    refine external (s := ⟨r,.poll .stdin⟩) (m := m) (r := .move (Console.read r none) [])
      (ys := ys) (x := x) (eof := eof) (false,w.head?) rfl (by trivial) eq ?_
    exact next _ ⟨tail_ne w,by trivial⟩
  · simp only [action,Console.step,Bus.run,Console.poll] at hit
    cases hit

theorem history_all (v : History x.args m s eof w ys) : All x s m eof w ys := by
  induction v with
  | stop eq => exact stopped eq
  | move eq _ ih => exact moving eq ih
  | read eq _ ih => exact reading eq ih

end Uxn.ZK.Proof.Universal.Controller.Capture

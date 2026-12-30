import ZKVM.Transparent.Machine

/-! The simulation overlay in the lazy-sampling proof and the public
state transformer remember precisely the same first answer. Failure in
the public monad erases the final state, including after a timeout. -/
namespace Uxn.ZK.Transparent
open Proof.Oracles
open Proof.Oracles.Simulation (Memo resolve)
open Cost
open private change_eq unchange_eq liftStep from ZKVM.Transparent.Machine

abbrev Client := Proof.Oracles.Tree

def table (m : Memo) : Bits → Option Bool := fun k => m.lookup k

def serve (H : Oracle) {α : Type} : Client α → Memo → α × Memo
  | .done x, m => (x,m)
  | .ask k p f, m =>
    let z := resolve m k p (H k)
    serve H (f z.1) z.2

variable (H : Oracle)

theorem serve_bind {α β : Type} (t : Client α) (f : α → Client β) (m : Memo) :
    serve H (t.bind f) m = serve H (f (serve H t m).1) (serve H t m).2 := by
  induction t generalizing m with
  | done => rfl
  | ask k p next ih => simp only [Tree.bind,serve]; exact ih _ _

theorem serve_indexed {α : Type} (r : Coins) (t : Client α) (m : Memo) :
    (t.run (overlay indexed) (r,m)).1 = (serve (r ∘ keyIndex) t m).1 := by
  induction t generalizing m with
  | done => rfl
  | ask k p next ih => simp only [Tree.run,serve]; exact ih _ _

private theorem answer (m : Memo) (k : Bits) (p : Option Bool) :
    H.answer k p (table m) =
      some ((resolve m k p (H k)).1,table (resolve m k p (H k)).2) := by
  cases h : m.lookup k with
  | some b => simp [Oracle.answer,resolve,table,h]
  | none =>
    simp only [Oracle.answer,resolve,table,h,Option.some.injEq,Prod.mk.injEq,true_and]
    funext j
    by_cases e : j = k
    · simp [e,table]
    · simp [table,List.lookup_cons,beq_eq_false_iff_ne.mpr e]

def outcome {α : Type} (v : Option α × Memo) :=
  v.1.map fun a => (a,table v.2)

theorem sim_run (M : Proof.Cost.Machine) (t : Nat) (q : Fin M.states)
    (s : Cost.Stack → Bits) (r : Coins) (m : Memo) :
    (machine .simulation M).run H.answer t q.succ s r (table m) =
      outcome (serve H (steps M .simulation t q (s ∘ stack) r) m) := by
  induction t generalizing q s r m with
  | zero => rfl
  | succ t ih =>
    erw [Machine.run,steps]
    simp only [machine,Fin.cases_succ,Function.comp_def]
    cases M.step q (fun i => (s (stack i)).head?) (r 0) with
    | halt => rfl
    | move j act =>
      simp only [liftStep,change_eq]
      have eq : (fun i => Proof.Cost.edit (act (back i)) (s i)) ∘ stack =
          fun i => Proof.Cost.edit (act i) (s (stack i)) := by
        funext i; cases i <;> rfl
      rw [← eq]
      exact ih _ _ _ _
    | query next p =>
      simp only [liftStep,reduceCtorEq,false_and,if_false,serve,bind,StateT.bind,
        answer,Option.bind_some]
      refine (ih (next (resolve m (s .aux) p (H (s .aux))).1)
        (fun | .aux => [] | i => s i) (r ∘ Nat.succ) (resolve m (s .aux) p (H (s .aux))).2).trans ?_
      congr 3
      funext i; cases i <;> rfl

def simulator (S : Proof.Simulator) : Simulator := ⟨machine .simulation S.machine,S.degree⟩

theorem sim_eval (S : Proof.Simulator) (x : Bits) (r : Coins) (m : Memo) :
    (simulator S).eval H.answer x r (table m) =
      outcome (serve H (ppt S .simulation x r) m) := by
  refine (sim_run H S.machine ((x.length+2)^S.degree) S.machine.start
    (fun | .io => x | _ => []) r m).trans ?_
  unfold ppt exec
  congr 3
  funext i; cases i <;> rfl

def ordinary : Query Session := fun k _ => H.answer k none

theorem player_run (M : Machine) (t : Nat) (q : Fin M.states)
    (s : Cost.Stack → Bits) (r : Coins) (m : Memo) :
    M.run (ordinary H) t q s r (table m) =
      outcome (serve H (steps (adversary M) .readOnly t q (s ∘ stack) r) m) := by
  induction t generalizing q s r m with
  | zero => rfl
  | succ t ih =>
    erw [steps,Machine.run]
    have eq : (fun i => (s (stack i)).head?) ∘ back = fun i => (s i).head? := by
      funext i; cases i <;> rfl
    simp only [adversary,Function.comp_apply,eq]
    cases M.step q (fun i => (s i).head?) (r 0) with
    | halt => rfl
    | move j act =>
      simp only [unchange_eq]
      exact ih j (fun i => edit (act i) (s i)) _ _
    | query next p =>
      simp only [Option.isSome_none,Bool.false_eq_true,and_false,if_false,serve,bind,
        StateT.bind,ordinary,answer,Option.bind_some]
      refine (ih (next (resolve m (s .aux) none (H (s .aux))).1)
        (fun | .aux => [] | i => s i) (r ∘ Nat.succ) (resolve m (s .aux) none (H (s .aux))).2).trans ?_
      congr 3
      funext i; cases i <;> rfl

theorem player_eval (M : Machine) (t : Nat) (x : Bits) (r : Coins) (m : Memo) :
    M.eval (ordinary H) t x r (table m) =
      outcome (serve H (exec (adversary M) .readOnly t x r) m) := by
  refine (player_run H M t M.start (fun | .io => x | _ => []) r m).trans ?_
  unfold exec
  congr 3
  funext i; cases i <;> rfl

end Uxn.ZK.Transparent

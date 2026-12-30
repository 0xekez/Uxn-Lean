import ZKVM.Proof.Oracles.Indexed
import ZKVM.Proof.Seed.Base

/-! Read-only machine refinement. State zero represents a failed program
instruction in the lazy-sampling calculus. Every other step, coin position,
and query key is preserved exactly. Adversaries translate in the reverse
direction with the program argument erased, as in the public games. -/
namespace Uxn.ZK.Transparent
open Proof.Oracles
open Proof.Seed (read)
open Cost

def stack : Proof.Cost.Stack → Cost.Stack
  | .io => .io
  | .key => .aux
  | .work => .work

def back : Cost.Stack → Proof.Cost.Stack
  | .io => .io
  | .aux => .key
  | .work => .work

def change : Proof.Cost.Edit → Edit
  | .keep => .keep
  | .pop => .pop
  | .push b => .push b

def unchange : Edit → Proof.Cost.Edit
  | .keep => .keep
  | .pop => .pop
  | .push b => .push b

private theorem change_eq (a : Proof.Cost.Edit) (s : Bits) :
    edit (change a) s = Proof.Cost.edit a s := by cases a <;> rfl

private theorem unchange_eq (a : Edit) (s : Bits) :
    Proof.Cost.edit (unchange a) s = edit a s := by cases a <;> rfl

private def liftStep {k : Nat} (mode : Proof.Cost.Access) :
    Proof.Cost.Instruction (Fin k) → Cost.Instruction (Fin (k+1))
  | .halt => .halt
  | .move q act => .move q.succ (fun i => change (act (back i)))
  | .query next p =>
    if mode = .readOnly ∧ p.isSome then .move 0 (fun _ => .keep)
    else .query (Fin.succ ∘ next) p

def machine (mode : Proof.Cost.Access) (M : Proof.Cost.Machine) : Machine where
  states := M.states+1
  start := M.start.succ
  step q s b := Fin.cases (.move 0 fun _ => .keep)
    (fun j => liftStep mode (M.step j (s ∘ stack) b)) q

def adversary (M : Machine) : Proof.Cost.Machine where
  states := M.states
  start := M.start
  step q s b :=
    match M.step q (s ∘ back) b with
    | .halt => .halt
    | .move j act => .move j (fun i => unchange (act (stack i)))
    | .query next _ => .query next none

def player (A : PPT) : Proof.Cost.PPT := ⟨adversary A.machine,A.degree⟩

variable (H : Oracle)

private theorem failed (M : Proof.Cost.Machine) (t : Nat) (s : Cost.Stack → Bits) (r : Coins) :
    (machine .readOnly M).run H.read t (0 : Fin (M.states+1)) s r = none := by
  induction t generalizing s r with
  | zero => rfl
  | succ t ih =>
    erw [Machine.run]
    simp only [machine,Fin.cases_zero]
    exact ih _ _

theorem machine_read (M : Proof.Cost.Machine) (t : Nat) (q : Fin M.states)
    (s : Cost.Stack → Bits) (r : Coins) :
    (machine .readOnly M).run H.read t q.succ s r =
      read H (steps M .readOnly t q (s ∘ stack) r) := by
  induction t generalizing q s r with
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
      exact ih _ _ _
    | query next p =>
      cases p with
      | some b =>
        simp only [liftStep,Option.isSome_some,and_self,if_true]
        exact failed H M _ _ _
      | none =>
        simp only [liftStep,Option.isSome_none,Bool.false_eq_true,and_false,if_false,
          Proof.Seed.read]
        refine (ih (next (H (s .aux))) (fun | .aux => [] | i => s i) (r ∘ Nat.succ)).trans ?_
        congr 2
        funext i; cases i <;> rfl

theorem machine_eval (M : Proof.Cost.Machine) (t : Nat) (x : Bits) (r : Coins) :
    (machine .readOnly M).eval H.read t x r = read H (exec M .readOnly t x r) := by
  refine (machine_read H M t M.start (fun | .io => x | _ => []) r).trans ?_
  unfold exec
  congr 2
  funext i; cases i <;> rfl

theorem adversary_read (M : Machine) (t : Nat) (q : Fin M.states)
    (s : Cost.Stack → Bits) (r : Coins) :
    read H (steps (adversary M) .readOnly t q (s ∘ stack) r) =
      M.run H.read t q s r := by
  induction t generalizing q s r with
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
      exact ih j (fun i => edit (act i) (s i)) _
    | query next p =>
      simp only [Option.isSome_none,Bool.false_eq_true,and_false,if_false,Proof.Seed.read]
      refine Eq.trans ?_ (ih (next (H (s .aux))) (fun | .aux => [] | i => s i) (r ∘ Nat.succ))
      congr 2
      funext i; cases i <;> rfl

theorem adversary_eval (M : Machine) (t : Nat) (x : Bits) (r : Coins) :
    read H (exec (adversary M) .readOnly t x r) = M.eval H.read t x r := by
  refine Eq.trans ?_ (adversary_read H M t M.start (fun | .io => x | _ => []) r)
  unfold exec
  congr 2
  funext i; cases i <;> rfl

theorem read_bind {α β : Type} (t : Proof.Oracles.Tree α) (f : α → Proof.Oracles.Tree β) :
    read H (t.bind f) = read H (f (read H t)) := by
  induction t with
  | done => rfl
  | ask k p next ih => exact ih (H k)

theorem keyIndex_eq (k : Bits) : Game.withOracle.keyIndex k = keyIndex k := by
  induction k with
  | nil => rfl
  | cons b k ih =>
    cases b <;> simp [Game.withOracle.keyIndex,keyIndex] at * <;> omega

theorem indexed_read {α : Type} (t : Proof.Oracles.Tree α) (r : Coins) :
    t.eval indexed r = read (r ∘ keyIndex) t := by
  induction t with
  | done => rfl
  | ask k p next ih => exact ih (r (keyIndex k))

end Uxn.ZK.Transparent

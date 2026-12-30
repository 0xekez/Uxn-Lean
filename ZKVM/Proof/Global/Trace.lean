import ZKVM.Proof.Global.Step

/-!
The uncompressed trace has one row per tick after the deterministic
prefix, including observation of termination and halt padding. The
link across a recursive cut is an equality of complete states.
-/
namespace Uxn.ZK.Proof.Global

structure Row where
  before : State
  token : Token

def Row.move (row : Row) := step row.before row.token

def writes (rows : List Row) := rows.filterMap (·.move.write)

inductive Linked : State → List Row → State → Prop
  | nil : Linked q [] q
  | cons (row : Row) (tail : Linked row.move.next rows r) :
      Linked row.before (row :: rows) r

/-- An inactive input slot contains no information about unread stdin. -/
def Row.ofInput (q : State) (w : Stdin) : Row :=
  ⟨q,if (step q none).reads then w.head? else none⟩

theorem Row.move_ofInput (q : State) (w : Stdin) :
    (ofInput q w).move = step q w.head? := by
  simp only [ofInput,move]
  split
  · rfl
  · next no =>
    cases q with
    | stopped => rfl
    | live s eof =>
      revert no
      rw [step,step]
      split <;> simp

def record : Nat → State → Stdin → List Row
  | 0, _, _ => []
  | n+1, q, w =>
    let row := Row.ofInput q w
    row :: record n row.move.next (suffix row.move w)

variable {n : Nat} {q r : State} {w : Stdin} {rows : List Row} {y : PublicOutput}

theorem writes_cons (row : Row) (rows : List Row) :
    writes (row::rows) = row.move.write.toList ++ writes rows := by
  unfold writes
  rw [List.filterMap_cons]
  cases row.move.write <;> rfl

theorem record_valid (h : Meets n q w y) :
    Linked q (record n q w) (.stopped y.exitCode) ∧ writes (record n q w) = y.writes := by
  induction n generalizing q w y with
  | zero =>
    cases q with
    | live => exact (show False from h.2).elim
    | stopped c => rw [h.2,h.1]; exact ⟨.nil,rfl⟩
  | succ n ih =>
    obtain ⟨rest,rfl,next⟩ := advance h
    obtain ⟨link,out⟩ := ih next
    rw [record,writes_cons]
    rw [← Row.move_ofInput q w] at link out ⊢
    exact ⟨.cons (Row.ofInput q w) link,
      congrArg (fun xs => (Row.ofInput q w).move.write.toList ++ xs) out⟩

end Uxn.ZK.Proof.Global

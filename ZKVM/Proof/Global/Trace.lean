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

theorem record_length (n : Nat) (q : State) (w : Stdin) : (record n q w).length = n := by
  induction n generalizing q w with
  | zero => rfl
  | succ n ih => simp [record,ih]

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

theorem Linked.recover (link : Linked q rows r) (last : Meets n r w y) :
    ∃ input, Meets (rows.length+n) q input ⟨writes rows ++ y.writes,y.exitCode⟩ := by
  induction link with
  | nil => rw [List.length_nil,Nat.zero_add]; exact ⟨w,last⟩
  | cons row tail ih =>
    obtain ⟨xs,h⟩ := ih last
    rw [List.length_cons,Nat.succ_add,writes_cons,List.append_assoc]
    exact prepend (q := row.before) row.token h

theorem Linked.sound {code : UInt32} (link : Linked q rows (.stopped code)) :
    ∃ input, Meets rows.length q input ⟨writes rows,code⟩ := by
  simpa using link.recover (n := 0) (w := []) (y := ⟨[],code⟩) ⟨rfl,rfl⟩

theorem Linked.append {p : State} {xs ys : List Row}
    (left : Linked p xs q) (right : Linked q ys r) : Linked p (xs ++ ys) r := by
  induction left with
  | nil => exact right
  | cons row _ ih => exact .cons row (ih right)

theorem linked_join (p r : State) (xs ys : List Row) :
    Linked p (xs ++ ys) r ↔ ∃ mid, Linked p xs mid ∧ Linked mid ys r := by
  refine ⟨?_,fun ⟨_,x,y⟩ => x.append y⟩
  intro link
  induction xs generalizing p with
  | nil => exact ⟨_,.nil,link⟩
  | cons row xs ih =>
    cases link with
    | cons _ h =>
      obtain ⟨mid,left,right⟩ := ih _ h
      exact ⟨mid,.cons row left,right⟩

end Uxn.ZK.Proof.Global

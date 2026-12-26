import ZKVM.Proof.Universal.Paged.Partial

/-! A fresh frame normally costs one span regardless of its width.
Already answered prefixes use the saved tape offset. Mixed prior answers
and nonuniform request lengths are handled in specification order. -/
namespace Uxn.ZK.Proof.Universal.Paged
open RO Journal

private def unused (ix : Prior.Index) (a : Frame) (n : Nat) : Bool :=
  match ix.current with
  | none => true
  | some _ =>
    let page := Prior.page ix a.get
    (List.range n).all fun j => (page.get j).isNone

private theorem unused_eq (ix : Prior.Index) (a : Frame) (n : Nat)
    (ok : unused ix a n) (j : Nat) (lt : j<n) : (Prior.page ix a.get).get j = none := by
  rcases ix with ⟨_|p⟩
  · rfl
  · simp only [unused,List.all_eq_true,List.mem_range,Option.isNone_iff_eq_none] at ok
    exact ok j lt

private theorem missing (n : Nat) (a : Frame) (s : State) (no : s.book[a]? = none)
    (empty : unused s.original a n) :
    ∀ j, 0 ≤ j → j < 0+n → s.oracle.table.lookup (key (a.get ()) j) = none := by
  intro j _ lt
  refine (s.matchesTable a j).trans ?_
  rw [no, Option.getD_none,locate]
  exact unused_eq _ _ _ empty j (by omega)

private theorem recorded (n : Nat) (a : Frame) (s : State) (p : Span) (ps : List Span)
    (hit : s.book[a]? = some (p::ps)) (first : p.lo = 0 ∧ n ≤ p.count) :
    Block.digest n (a.get ()) s.oracle = (draw s.tape p.offset n,s.oracle) := by
  apply known
  intro j hj
  refine (s.matchesTable a j).trans ?_
  simp [hit,locate,first.1,hj.trans_le first.2]

private def fetch (n : Nat) (a : Frame) (s : State) : Bits × State :=
  match saved : s.book[a]? with
  | none =>
    if clear : unused s.original a n then
      (draw s.tape s.used n,push s a 0 n [] (by rw [saved]; rfl) (missing n a s saved clear))
    else partialRead n a s
  | some [] => partialRead n a s
  | some (p::_) =>
    if p.lo = 0 ∧ n ≤ p.count then (draw s.tape p.offset n,s)
    else partialRead n a s

private theorem fetch_eq (n : Nat) (a : Frame) (s : State) :
    let z := fetch n a s
    (z.1,z.2.oracle) = Block.digest n (a.get ()) s.oracle := by
  unfold fetch
  split
  · split
    · rename_i saved clear
      exact push_eq s a 0 n [] (by rw [saved]; rfl) (missing n a s saved clear)
    · exact partialRead_eq ..
  · exact partialRead_eq ..
  · split
    · rename_i p ps hit first
      exact (recorded n a s p ps hit first).symm
    · exact partialRead_eq ..

def digest (n : Nat) (a : Frame) (s : State) : Bits × State :=
  match s.openings[(n,a)]? with
  | some bits => (bits,s)
  | none => fetch n a s

theorem digest_eq (n : Nat) (a : Frame) (s : State) :
    let z := digest n a s
    (z.1,z.2.oracle) = Block.digest n (a.get ()) s.oracle := by
  unfold digest
  split
  · rename_i v hit
    exact (s.valid _ _ hit s.oracle (fun _ _ e => e)).symm
  · exact fetch_eq ..

end Uxn.ZK.Proof.Universal.Paged

import ZKVM.Proof.Universal.Paged.Book

/-! A partially answered request must skip already programmed positions.
These cases can arise for arbitrary initial histories and different
request lengths at the same frame. Each missing bit makes one span. -/
namespace Uxn.ZK.Proof.Universal.Paged
open RO Journal
open private Batch.ask_cons from ZKVM.Proof.RO.Machine

private def single (a : Frame) (j : Nat) (s : State) : Bool × State :=
  let row := s.book[a]?.getD []
  match hit : locate s.tape j (Prior.page s.original a.get) row with
  | some b => (b,s)
  | none =>
    (s.tape s.used,push s a j 1 row rfl (by
      intro i lo hi
      rw [show i = j by omega]
      exact (s.matchesTable a j).trans hit))

private theorem single_eq (a : Frame) (j : Nat) (s : State) :
    let z := single a j s
    (z.1,z.2.oracle) = RO.bit (key (a.get ()) j) s.oracle := by
  unfold single
  dsimp only
  split
  · rename_i b hit
    have prior : s.oracle.table.lookup (key (a.get ()) j) = some b :=
      (s.matchesTable a j).trans hit
    simp only [RO.bit,Oracle.answer,prior]
  · rename_i miss
    have prior : s.oracle.table.lookup (key (a.get ()) j) = none :=
      (s.matchesTable a j).trans miss
    simp only [RO.bit,Oracle.answer,prior]
    simp only [Option.getD_none,push,State.oracle,view,restore,
      append,Nat.add_zero,Function.comp_def,Nat.succ_add,Nat.add_succ]

private def walk (a : Frame) : List Nat → Bits → State → Bits × State
  | [], acc, s => (acc.reverse,s)
  | j::js, acc, s =>
    let step := single a j s
    walk a js (step.1::acc) step.2

private theorem walk_eq (a : Frame) (js : List Nat) (acc : Bits) (s : State) :
    let z := walk a js acc s
    let w := Batch.ask (js.map (key (a.get ()))) s.oracle
    (z.1,z.2.oracle) = (acc.reverse ++ w.1,w.2) := by
  induction js generalizing acc s with
  | nil => simp [walk,Batch.ask]; constructor <;> rfl
  | cons j js ih =>
    simp only [walk,List.map_cons,Batch.ask_cons]
    rw [ih,← single_eq]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]

def partialRead (n : Nat) (a : Frame) (s : State) : Bits × State :=
  walk a (List.range n) [] s

theorem partialRead_eq (n : Nat) (a : Frame) (s : State) :
    let z := partialRead n a s
    (z.1,z.2.oracle) = Block.digest n (a.get ()) s.oracle := by
  simpa [partialRead,Block.digest,Batch.requests] using walk_eq a (List.range n) [] s

end Uxn.ZK.Proof.Universal.Paged

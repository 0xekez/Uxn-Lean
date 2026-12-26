import ZKVM.Proof.Universal.Bus

/-! A local bus constraint can read only the packet in its own row.
The memory lemma later supplies the history of the old values. -/
namespace Uxn.ZK.Proof.Universal.Bus

inductive Matches : Bus α → List Access → α → Prop
  | done : Matches (.done x) [] x
  | read : Matches (f b) xs x → Matches (.read a f) (⟨a,b,b⟩ :: xs) x
  | write : Matches q xs x → Matches (.write a b q) (⟨a,c,b⟩ :: xs) x

theorem recorded (p : Bus α) (m : Store) : Matches p (p.record m) (p.run m).1 := by
  induction p generalizing m with
  | done => exact .done
  | read _ _ ih => exact .read (ih _ _)
  | write _ _ _ ih => exact .write (ih _)

theorem sequence (p : Bus α) (m : Store) (ys : List Access) :
    Consistent m (p.record m ++ ys) ↔ Consistent (p.run m).2 ys := by
  induction p generalizing m with
  | done => rfl
  | read _ _ ih => simp only [record,run,List.cons_append,Consistent,Access.apply,
      Function.update_eq_self,true_and,ih]
  | write _ _ _ ih => simp only [record,run,List.cons_append,Consistent,Access.apply,true_and,ih]

theorem Matches.sound {p : Bus α} {xs ys : List Access} {x : α} {m : Store}
    (h : Matches p xs x) (ok : Consistent m (xs ++ ys)) :
    (p.run m).1 = x ∧ Consistent (p.run m).2 ys := by
  induction h generalizing m with
  | done => exact ⟨rfl,ok⟩
  | @read f b xs x a _ ih =>
    simp only [List.cons_append,Consistent,Access.apply] at ok
    obtain ⟨rfl,rest⟩ := ok
    rw [Function.update_eq_self] at rest
    exact ih rest
  | write _ ih => exact ih ok.2

theorem run_then (p : Bus α) (k : α → Bus β) (m : Store) :
    (p.bind k).run m = (k (p.run m).1).run (p.run m).2 := by
  induction p generalizing m with
  | done => rfl
  | read _ _ ih => exact ih _ _
  | write _ _ _ ih => exact ih _

end Uxn.ZK.Proof.Universal.Bus

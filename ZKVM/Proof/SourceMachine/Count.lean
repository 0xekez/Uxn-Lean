import ZKVM.Proof.SourceMachine.Parse

/-! The unary length in Code.listBits is itself a loop counter.
An inner length is pushed above the unconsumed outer iterations. -/
namespace Uxn.ZK.Proof.Compiler.Routine
open Compute

def keepBits (keep : Bool) (x : Bits) := if keep then x else []

private def forward (keep b : Bool) := if keep then send b else (give ()).seq (give ())

private theorem forwarded (keep b : Bool) (i k w z : Bits) :
    (forward keep b).Acts ⟨i,k,frame z ++ w⟩ 2 ()
      ⟨i,k,frame (keepBits keep [b] ++ z) ++ w⟩ := by
  cases keep
  · exact (given _ ()).seq (given _ ())
  · exact sent i k w b z

private def route (keep : Bool) : Option Bool → Routine (Unit ⊕ Unit)
  | some true => ((forward keep true).seq (cons true).toKey).map (fun _ => .inl ())
  | _ => (forward keep false).map (fun _ => .inr ())

private def step (keep : Bool) (_ : Unit) := uncons.bind (route keep)

theorem nat_cons (n : Nat) : Code.bits (n+1) = true :: Code.bits n :=
  congrArg (· ++ [false]) (unary_succ n)

private theorem log (keep b : Bool) (s z : Bits) :
    (keepBits keep (b::s)).reverse ++ z =
      (keepBits keep s).reverse ++ (keepBits keep [b] ++ z) := by
  cases keep <;> simp [keepBits]

private theorem logged (keep : Bool) (n m : Nat) (r z i k w : Bits) :
    (loop (step keep) ()).Acts
      ⟨frame (Code.bits n ++ r) ++ i,frame (unary m) ++ k,frame z ++ w⟩ (6*n+4) ()
      ⟨frame r ++ i,frame (unary (n+m)) ++ k,
        frame ((keepBits keep (Code.bits n)).reverse ++ z) ++ w⟩ := by
  induction n generalizing m z with
  | zero =>
    rw [Nat.zero_add m, show (keepBits keep (Code.bits (0:Nat))).reverse = keepBits keep [false] by cases keep <;> rfl]
    exact Acts.stop (body := step keep) (a := ())
      ((uncons_bit i _ _ false r).bind (q := route keep)
        ((forwarded keep false _ _ _ z).map (fun _ => (.inr () : Unit ⊕ Unit))))
  | succ n ih =>
    rw [nat_cons,List.cons_append,log,Nat.succ_add,← Nat.add_succ,
      show 6*(n+1)+4 = 2+(2+2)+(6*n+4) by omega]
    have work := forwarded keep true (frame (Code.bits n ++ r) ++ i) (frame (unary m) ++ k) w z
    have tick := (cons_bit k (frame (Code.bits n ++ r) ++ i) (frame (keepBits keep [true] ++ z) ++ w) true (unary m)).key
    rw [← unary_succ] at tick
    exact Acts.again (body := step keep) (a := ()) (x := ())
      ((uncons_bit i _ _ true (Code.bits n ++ r)).bind (q := route keep)
        ((work.seq tick).map (fun _ => (.inl () : Unit ⊕ Unit)))) (ih (m+1) _)

def readCount (keep : Bool) := (put false).toKey.seq (loop (step keep) ())

theorem counted (keep : Bool) (n : Nat) (r z i k w : Bits) :
    (readCount keep).Acts
      ⟨frame (Code.bits n ++ r) ++ i,k,frame z ++ w⟩ (1+(6*n+4)) ()
      ⟨frame r ++ i,frame (unary n) ++ k,frame ((keepBits keep (Code.bits n)).reverse ++ z) ++ w⟩ :=
  (put_bit k _ _ false).key.seq (logged keep n 0 r z i k w)

end Uxn.ZK.Proof.Compiler.Routine

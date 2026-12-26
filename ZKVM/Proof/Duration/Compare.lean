import ZKVM.Proof.Duration.Decrease

/-! Compare two arbitrary length streams in lockstep. Return the
prefix test and the untouched suffix after the compared positions. -/
namespace Uxn.ZK.Proof.Compiler.Routine

def matchesHead (x y : Bits) := decide (y = x ++ y.drop x.length)

private def compareBit (ok b : Bool) : Option Bool → Routine (Bool ⊕ Unit)
  | none => (put false).map (fun _ => .inl false)
  | some c => give (.inl (ok && (b == c)))

private def readNext (ok : Bool) : Option Bool → Routine (Bool ⊕ Unit)
  | none => (cons ok).map (fun _ => .inr ())
  | some b => uncons.bind (compareBit ok b)

private def checkNext (ok : Bool) := (uncons.onStacks swapWork).bind (readNext ok)

private theorem compared (i k w x y : Bits) (ok : Bool) :
    (loop checkNext ok).Acts ⟨frame y ++ i,k,frame x ++ w⟩ (5*x.length+4) ()
      ⟨frame ((ok && matchesHead x y)::y.drop x.length) ++ i,k,w⟩ := by
  induction x generalizing y ok with
  | nil =>
    rw [show (ok && matchesHead [] y) = ok by simp [matchesHead],List.length_nil,List.drop_zero]
    exact Acts.stop (body := checkNext) (a := ok)
      (((uncons_nil w k (frame y ++ i)).onStacks swapWork).bind (q := readNext ok)
        ((cons_bit i k w ok y).map (fun _ => (.inr () : Bool ⊕ Unit))))
  | cons b x ih =>
    rw [List.length_cons,show 5*(x.length+1)+4 = 2+(2+1)+(5*x.length+4) by omega]
    have first := (uncons_bit w k (frame y ++ i) b x).onStacks swapWork
    cases y with
    | nil =>
      have eq : (ok && matchesHead (b::x) []) = (false && matchesHead x []) := by
        simp [matchesHead]
      rw [eq,show ([] : Bits).drop (x.length+1) = ([] : Bits).drop x.length by simp]
      exact Acts.again (body := checkNext) (a := ok) (x := false)
        (first.bind (q := readNext ok)
          ((uncons_nil i k (frame x ++ w)).bind (q := compareBit ok b)
            ((put_bit i k (frame x ++ w) false).map (fun _ => (.inl false : Bool ⊕ Unit)))))
        (ih [] false)
    | cons c y =>
      have eq : (ok && matchesHead (b::x) (c::y)) = ((ok && (b == c)) && matchesHead x y) := by
        cases b <;> cases c <;> simp [matchesHead]
      rw [eq,List.drop_succ_cons]
      exact Acts.again (body := checkNext) (a := ok) (x := ok && (b == c))
        (first.bind (q := readNext ok)
          ((uncons_bit i k (frame x ++ w) c y).bind (q := compareBit ok b)
            (given _ (.inl (ok && (b == c)) : Bool ⊕ Unit)))) (ih y _)

def strip := (separate.seq save).seq (loop checkNext true)

theorem stripped (x y : Bits) :
    strip.Carries (frame (pair x y)) (10*x.length+8+(8*x.length+8)+(5*x.length+4))
      (frame (matchesHead x y :: y.drop x.length)) := by
  intro i k w
  have last := compared i k w x y true
  rw [Bool.true_and] at last
  exact ((separate_pair i k w x y).seq (saved _ _ _ x)).seq last

end Uxn.ZK.Proof.Compiler.Routine

namespace Uxn.ZK.Proof.Stream
open Compiler Compute
variable {I : Type} {e : Source I} {x y : I → Bits}

theorem Produces.strip (a : Produces e x) (b : Produces e y) :
    Produces e (fun i => Routine.matchesHead (x i) (y i) :: (y i).drop (x i).length) := by
  have size := a.fits
  refine (a.pair b).apply Routine.strip ?_ fun _ => Routine.stripped _ _
  with_reducible
    repeat' first | assumption | apply Fits.add | apply Fits.const | apply Fits.left (Poly.const _)

/-- Stripping the spent ticks from a unary clock computes both the deadline
test and the time that remains for the rest of the program. -/
theorem Produces.spend {m n : I → Nat}
    (spent : Produces e (fun i => unary (m i))) (total : Produces e (fun i => unary (n i))) :
    Flag e (fun i => decide (m i ≤ n i)) ∧ Produces e (fun i => unary (n i - m i)) := by
  have run := spent.strip total
  constructor
  · refine (run.head (·.getD false)).congr fun i => ?_
    simp only [List.head?_cons,Option.getD_some,List.cons.injEq,and_true,Routine.matchesHead,
      unary,List.length_replicate,List.drop_replicate,← List.replicate_add]
    rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
    constructor
    · intro h
      have eq := congrArg List.length h
      simp only [List.length_replicate] at eq
      omega
    · intro le
      rw [Nat.add_sub_of_le le]
  · exact run.tail.congr fun _ => by simp [unary,List.drop_replicate]

end Uxn.ZK.Proof.Stream

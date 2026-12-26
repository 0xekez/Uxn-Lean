import ZKVM.Proof.OracleMachine.Select

/-! Loop composition with the complete state of the shared oracle at each step. -/
namespace Uxn.ZK.Proof.Stream
open Compiler Compute
open private Routine.round Routine.dispatch from ZKVM.Proof.Stack.Loop

namespace Sends
variable {v : Port} {x y z : Bits} {g h k : Oracle} {n m : Nat} {p : Routine Unit}

theorem finish (a : Sends v p x g n (false::y) h) :
    Sends v p.repeatUntil x g (n+2) y h :=
  fun i w => Moves.stop (body := Routine.round p) (a := ())
    ((a i w).seq ((Moves.pure v h (Routine.uncons_bit i v.key w false y)).map Routine.dispatch))

theorem more (a : Sends v p x g n (true::y) h)
    (b : Sends v p.repeatUntil y h m z k) :
    Sends v p.repeatUntil x g (n+2+m) z k :=
  fun i w => Moves.again (body := Routine.round p) (a := ()) (a' := ())
    ((a i w).seq ((Moves.pure v h (Routine.uncons_bit i v.key w true y)).map Routine.dispatch))
    (b i w)

theorem loop (v : Port) (p : Routine Unit) (state : Nat → Bits) (g : Nat → Oracle)
    (out : Bits) (n cap : Nat)
    (step : ∀ j ≤ n, ∃ t ≤ cap, Sends v p (state j) (g j) t (transition state out n j)
      (g (min (j+1) n))) :
    ∃ t ≤ (n+1)*(cap+2), Sends v p.repeatUntil (state 0) (g 0) t out (g n) := by
  suffices ∀ left j, j+left = n → ∃ t ≤ (left+1)*(cap+2),
      Sends v p.repeatUntil (state j) (g j) t out (g n) from this n 0 (by omega)
  intro left
  induction left with
  | zero =>
    intro j eq
    obtain ⟨_,cost,done⟩ := step j (by omega)
    rw [transition,if_neg (by omega),min_eq_right (by omega)] at done
    exact ⟨_,by rw [Nat.one_mul]; omega,done.finish⟩
  | succ m ih =>
    intro j eq
    obtain ⟨_,cost,act⟩ := step j (by omega)
    rw [transition,if_pos (by omega),min_eq_left (by omega)] at act
    obtain ⟨_,le,rest⟩ := ih (j+1) (by omega)
    exact ⟨_,by rw [Nat.succ_mul]; omega,act.more rest⟩

end Sends

variable {I : Type} {e : Source I} {mode : Cost.Access} {n : I → Nat}
  {state : I → Nat → Bits} {g : I → Nat → Oracle} {out : I → Bits}

theorem Calls.loop (count : Poly e.scale n) (start : Produces e (fun i => state i 0))
    (size : Bounded e.toClock n state)
    (step : Calls (stage e size) mode (fun a => g a.index a.pos)
      (fun a => transition (state a.index) (out a.index) (n a.index) a.pos)
      (fun a => g a.index (min (a.pos+1) (n a.index)))) :
    Calls e mode (fun i => g i 0) out (fun i => g i (n i)) := by
  obtain ⟨p,t,cost,ok⟩ := step
  obtain ⟨d,clock⟩ := cost.degree
  have enough (i : I) : ∃ u ≤ (n i+1)*(e.span i*(e.scale i+2)^d+2),
      Sends (.oracle mode) p.repeatUntil (state i 0) (g i 0) u (out i) (g i (n i)) :=
    Sends.loop _ p (state i) (g i) (out i) (n i) _ fun j le =>
      ⟨_,clock ⟨i,j,le⟩,ok ⟨i,j,le⟩⟩
  choose u hu work using enough
  exact (pure start mode _).seq ⟨p.repeatUntil,_,
    (Fits.left (count.add (Poly.const 1))
      (((Fits.span e.toClock).mul (Poly.power d)).add (Fits.const 2))).mono hu,work⟩

end Uxn.ZK.Proof.Stream

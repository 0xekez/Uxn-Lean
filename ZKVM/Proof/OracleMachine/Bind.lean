import ZKVM.Proof.OracleMachine.Read

/-! Sequence calls, keeping the pre-call data for the continuation. -/
namespace Uxn.ZK.Proof.Stream
open Compiler Compute

variable {I : Type} {e : Source I} {mode : Cost.Access}
  {g h k : I → Oracle} {x y : I → Bits}

theorem Sends.keep {v : Port} {p : Routine Unit} {x y : Bits} {g h : Oracle} {n : Nat}
    (act : Sends v p x g n y h) :
    Sends v ((Routine.copy.seq p).seq Routine.join) x g
      (14*x.length+12+n+(10*y.length+9)) (pair y x) h := by
  intro i w
  have a := Moves.pure v g (Routine.copied i v.key w x)
  exact (a.seq (act _ w)).seq (Moves.pure v h (Routine.joined i v.key w y x))

namespace Calls

theorem keep (c : Calls e mode g x h) :
    Calls e mode g (fun i => pair (x i) (e.data i)) h := by
  have input := e.fits
  have output := c.fits
  obtain ⟨p,t,cost,act⟩ := c
  refine ⟨_,_,?_,fun i => (act i).keep⟩
  with_reducible
    repeat' first | assumption | apply Fits.const | apply Fits.add | apply Fits.left (Poly.const _)

theorem bind (c : Calls e mode g x h)
    (next : ∀ {J : Type} {d : Source J} (a : J → I), Link e d a →
      Produces d (fun j => x (a j)) → Calls d mode (fun j => h (a j))
        (fun j => y (a j)) (fun j => k (a j))) :
    Calls e mode g y k := by
  let d : Source I := ⟨e.toClock,_,c.keep.fits⟩
  have both : Produces d (fun i => pair (x i) (e.data i)) := Produces.data _
  have link : Link e d id := ⟨both.second,Poly.base,Fits.span _⟩
  exact c.keep.seq (next id link both.first)

theorem map (c : Calls e mode g x h)
    (next : ∀ {J : Type} {d : Source J} (a : J → I), Link e d a →
      Produces d (fun j => x (a j)) → Produces d (fun j => y (a j))) :
    Calls e mode g y h := c.bind fun a l p => pure (next a l p) _ _

end Calls
end Uxn.ZK.Proof.Stream

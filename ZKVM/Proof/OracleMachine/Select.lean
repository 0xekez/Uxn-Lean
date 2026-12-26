import ZKVM.Proof.OracleMachine.Query

/-! Only the selected arm makes queries. -/
namespace Uxn.ZK.Proof.Stream
open Compiler Compute

theorem Sends.branch {v : Port} {p q : Routine Unit} {x y : Bits}
    {g h : Oracle} {b : Bool} {n : Nat}
    (act : Sends v (if b then p else q) x g n y h) :
    Sends v (p.branch q) (b::x) g (2+n) y h := by
  intro i w
  exact (Moves.pure v g (Routine.uncons_bit i v.key w b x)).bind
    (next := fun c => if c.getD false then p else q) (act i w)

namespace Calls
variable {I : Type} {e : Source I} {mode : Cost.Access} {g h : I → Oracle}
  {x : I → Bits} {b : I → Bool}

theorem cases (test : Flag e b)
    (yes : Calls (e.on (fun i => b i = true)) mode
      (fun i => g i.val) (fun i => x i.val) (fun i => h i.val))
    (no : Calls (e.on (fun i => b i = false)) mode
      (fun i => g i.val) (fun i => x i.val) (fun i => h i.val)) :
    Calls e mode g x h := by
  obtain ⟨p,u,left,ok⟩ := yes
  obtain ⟨q,w,right,other⟩ := no
  let cost (i : I) := if h : b i = true then u ⟨i,h⟩ else w ⟨i,Bool.eq_false_iff.mpr h⟩
  have bound : Fits e.toClock cost := by
    obtain ⟨l,hl⟩ := left.degree
    obtain ⟨r,hr⟩ := right.degree
    refine ((Fits.span e.toClock).mul ((Poly.power l).add (Poly.power r))).mono ?_
    intro i
    rw [Nat.mul_add]
    unfold cost
    split
    · next h => exact (hl ⟨i,h⟩).trans (Nat.le_add_right ..)
    · next h => exact (hr ⟨i,Bool.eq_false_iff.mpr h⟩).trans (Nat.le_add_left ..)
  have work (i : I) : Sends (.oracle mode) (if b i then p else q)
      (e.data i) (g i) (cost i) (x i) (h i) := by
    unfold cost
    by_cases hit : b i = true
    · rw [if_pos hit,dif_pos hit]
      exact ok ⟨i,hit⟩
    · rw [if_neg hit,dif_neg hit]
      exact other ⟨i,Bool.eq_false_iff.mpr hit⟩
  exact (pure (test.append (Produces.data e)) mode g).seq
    ⟨_,_,(Fits.const 2).add bound,fun i => (work i).branch⟩

theorem program {key : I → Bits} (g : I → Oracle) (data : Produces e key) (value : Flag e b) :
    Calls e .simulation g (fun i => [((g i).answer (key i) (some (b i))).1])
      (fun i => ((g i).answer (key i) (some (b i))).2) := by
  apply cases value
  · refine (query (fun i => g i.val) (z := some true) (.inl rfl) (data.on _)).congr ?_ ?_ <;>
      intro i <;> rw [i.property]
  · refine (query (fun i => g i.val) (z := some false) (.inl rfl) (data.on _)).congr ?_ ?_ <;>
      intro i <;> rw [i.property]

end Calls
end Uxn.ZK.Proof.Stream

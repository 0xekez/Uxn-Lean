import ZKVM.Proof.Compute.Data

/-!
Only the selected branch has to work at each index. The flag,
unlike an index, is a value computed by the bit machine.
-/
namespace Uxn.ZK.Proof.Compute
open Compiler

private def dropFlag (p : Routine Unit) := Routine.erase.seq p

private def control (test p q : Routine Unit) :=
  (Routine.copy.seq test).seq ((dropFlag p).branch (dropFlag q))

private theorem remove {x y : Bits} {p : Routine Unit} {m : Nat}
    (h : p.Carries (frame x) m (frame y)) :
    (dropFlag p).Carries (frame [] ++ frame x) (3+m) (frame y) := by
  intro i k w
  rw [List.append_assoc]
  exact (Routine.erased _ k w []).seq (h _ _ _)

private theorem control_cost {x y : Bits} {test p q : Routine Unit} {n m : Nat} {b : Bool}
    (c : test.Carries (frame x) n (frame [b]))
    (h : (if b then p else q).Carries (frame x) m (frame y)) :
    (control test p q).Carries (frame x) (14*x.length+12+n+(2+(3+m))) (frame y) := by
  intro i k w
  have first := (Routine.copied i k w x).seq (c _ _ _)
  have rest := remove h i k w
  rw [List.append_assoc] at rest
  refine first.seq ((Routine.uncons_bit _ k w b []).bind
    (q := fun c : Option Bool => if c.getD false then dropFlag p else dropFlag q) ?_)
  cases b <;> exact rest

variable {I : Type} {e : Env I} {b : I → Bool} {x y : I → Bits}

abbrev Bit (e : Env I) (b : I → Bool) := Computes e (fun i => [b i])

def Env.on (e : Env I) (p : I → Prop) := e.map (fun i : Subtype p => i.val)

theorem Computes.on (h : Computes e x) (p : I → Prop) :
    Computes (e.on p) (fun i => x i.val) := h.map _

theorem Bit.cases (c : Bit e b)
    (yes : Computes (e.on (fun i => b i = true)) (fun i => x i.val))
    (no : Computes (e.on (fun i => b i = false)) (fun i => x i.val)) :
    Computes e x := by
  obtain ⟨test,t,clock,flag⟩ := c
  obtain ⟨p,u,⟨d,hd⟩,left⟩ := yes
  obtain ⟨q,v,⟨f,hf⟩,right⟩ := no
  let cost (i : I) := if h : b i = true then u ⟨i,h⟩ else v ⟨i,Bool.eq_false_iff.mpr h⟩
  have poly : Poly e.scale cost := by
    refine ((Poly.power d).add (Poly.power f)).mono ?_
    intro i
    unfold cost
    split
    · next h => exact (hd ⟨i,h⟩).trans (Nat.le_add_right ..)
    · next h => exact (hf ⟨i,Bool.eq_false_iff.mpr h⟩).trans (Nat.le_add_left ..)
  have work (i : I) : (if b i then p else q).Carries
      (frame (e.data i)) (cost i) (frame (x i)) := by
    unfold cost
    by_cases h : b i = true
    · rw [if_pos h,dif_pos h]
      exact left ⟨i,h⟩
    · rw [if_neg h,dif_neg h]
      exact right ⟨i,Bool.eq_false_iff.mpr h⟩
  refine ⟨control test p q,_,?_,fun i => control_cost (flag i) (work i)⟩
  have input := e.small
  with_reducible
    repeat' first | assumption | apply Poly.const | apply Poly.add | apply Poly.mul

theorem Bit.ite (c : Bit e b) (yes : Computes e x) (no : Computes e y) :
    Computes e (fun i => if b i then x i else y i) := by
  apply c.cases
  · exact (yes.on _).congr (fun i => (if_pos i.property).symm)
  · exact (no.on _).congr (fun i => (if_neg (Bool.eq_false_iff.mp i.property)).symm)

theorem Bit.map {J : Type} (c : Bit e b) (a : J → I) :
    Bit (e.map a) (fun j => b (a j)) := Computes.map c a

end Uxn.ZK.Proof.Compute

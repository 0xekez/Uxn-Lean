import ZKVM.Proof.Compute.State

/-!
The tail of the input supplies the loop test. A polynomial bound
on the accumulator size suffices, even if each step is itself a
polynomial-time routine.
-/
namespace Uxn.ZK.Proof.Compute
open Compiler
variable {I : Type} {e : Env I} {x : I → Bits}

theorem fold (a : Computes e x) (acc : I → Bits → Bits)
    (init : Computes e (fun i => acc i []))
    (size : ∃ t, Poly e.scale t ∧ ∀ i s, s.length ≤ (x i).length → (acc i s).length ≤ t i)
    (step : ∀ {J : Type} {d : Env J} (f : J → I) (s : J → Bits) (b : J → Bool),
      Access e d f → Computes d (fun j => acc (f j) (s j)) → Bit d b →
      Computes d (fun j => acc (f j) (s j ++ [b j]))) :
    Computes e (fun i => acc i (x i)) := by
  let state := fun i t => pair ((x i).drop t) (acc i ((x i).take t))
  refine carry (state := state) a.small (a.pair init) ?_ ?_
  · obtain ⟨t,p,bound⟩ := size
    refine ⟨_,(((Poly.const 2).mul a.small).add (Poly.const 1)).add p,?_⟩
    intro i j _
    rw [show state _ _ = pair ((x i).drop j) (acc i ((x i).take j)) from rfl,pair_length]
    have le := bound i ((x i).take j) (by simp)
    rw [List.length_drop]
    omega
  intro J d f t access le st
  have left : Computes d (fun j => (x (f j)).drop (t j)) := Computes.first st
  have right : Computes d (fun j => acc (f j) ((x (f j)).take (t j))) := Computes.second st
  apply left.empty.cases
  · refine ((right.on _).cons false).congr fun j => ?_
    have h := List.isEmpty_iff_length_eq_zero.mp j.property
    rw [List.length_drop] at h
    have eq : t j.val = (x (f j.val)).length := by have := le j.val; omega
    dsimp only [Next]
    rw [eq,if_neg (Nat.lt_irrefl _),List.take_length]
  · have lt (j : {j // ((x (f j)).drop (t j)).isEmpty = false}) :
        t j.val < (x (f j.val)).length := by
      by_contra! h
      have h' := j.property
      rw [List.drop_eq_nil_of_le h] at h'
      cases h'
    have pushed := step (d := d.on (fun j => ((x (f j)).drop (t j)).isEmpty = false))
      (fun j => f j.val) (fun j => (x (f j.val)).take (t j.val))
      (fun j => ((x (f j.val)).drop (t j.val)).head?.getD false)
      (access.on _) (right.on _) ((left.on _).head (fun z => z.getD false))
    refine (((left.tail.on _).pair pushed).cons true).congr fun j => ?_
    dsimp only [Next,state]
    rw [if_pos (lt j),List.tail_drop,List.take_succ_eq_append_getElem (lt j),List.head?_drop,
      List.getElem?_eq_getElem (lt j)]
    rfl

theorem Computes.reverseAppend {y : I → Bits} (a : Computes e x) (b : Computes e y) :
    Computes e (fun i => (x i).reverse ++ y i) := by
  refine fold a (fun i s => s.reverse ++ y i) b
    ⟨_,a.small.add b.small,fun i z h => ?_⟩ ?_
  · simp only [List.length_append,List.length_reverse]; omega
  intro J d f s v _ current bit
  exact (bit.cons current).congr fun _ => by simp

theorem Computes.reverse (a : Computes e x) : Computes e (fun i => (x i).reverse) :=
  (a.reverseAppend (const e [])).congr fun _ => List.append_nil _

theorem Computes.append {y : I → Bits} (a : Computes e x) (b : Computes e y) :
    Computes e (fun i => x i ++ y i) :=
  (a.reverse.reverseAppend b).congr fun _ => by simp

end Uxn.ZK.Proof.Compute

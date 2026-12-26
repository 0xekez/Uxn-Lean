import ZKVM.Proof.Compute.Unary

/-!
A counted loop can use both the current index and the original
input. Store the index and the number of steps left separately.
-/
namespace Uxn.ZK.Proof.Compute
open Compiler

variable {I : Type} {e : Env I} {n : I → Nat}

theorem Count.iterate (a : Count e n) (state : I → Nat → Bits)
    (start : Computes e (fun i => state i 0)) (size : Short e n state)
    (step : ∀ {J : Type} {d : Env J} (f : J → I) (t : J → Nat),
      Access e d f → Count d t → (∀ j, t j < n (f j)) →
      Computes d (fun j => state (f j) (t j)) →
      Computes d (fun j => state (f j) (t j+1))) :
    Computes e (fun i => state i (n i)) := by
  let packed := fun i t => pair (unary (n i-t)) (pair (unary t) (state i t))
  refine carry (state := packed) a.bound (a.pair ((Count.const e 0).pair start)) ?_ ?_
  · obtain ⟨l,p,bound⟩ := size
    refine ⟨_,(((Poly.const 4).mul a.bound).add (Poly.const 2)).add p,?_⟩
    intro i j hj
    have le := bound i j hj
    simp only [packed,pair_length,unary_length]
    omega
  intro J d f t access le data
  have left : Count d (fun j => n (f j)-t j) := Computes.first data
  have index : Count d t := Computes.first (Computes.second data)
  have acc : Computes d (fun j => state (f j) (t j)) := Computes.second (Computes.second data)
  apply left.zero.cases
  · refine ((acc.on _).cons false).congr fun j => ?_
    have zero := eq_of_beq j.property
    have eq : t j.val = n (f j.val) := by have := le j.val; omega
    dsimp only [Next]
    rw [eq,if_neg (Nat.lt_irrefl _)]
  · let test := fun j => (n (f j)-t j == 0) = false
    have lt (j : Subtype test) : t j.val < n (f j.val) := by
      have h := j.property
      simp only [test,beq_eq_false_iff_ne] at h
      omega
    have more := step (d := d.on test) (fun j => f j.val) (fun j => t j.val)
      (access.on test) (index.on test) lt (acc.on test)
    refine (((left.pred.on test).pair ((index.succ.on test).pair more)).cons true).congr ?_
    intro j
    dsimp only [Next,packed]
    rw [if_pos (lt j),Nat.sub_sub]

end Uxn.ZK.Proof.Compute

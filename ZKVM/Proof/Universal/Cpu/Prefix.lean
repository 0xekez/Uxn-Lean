import ZKVM.Proof.Universal.Cpu.Air

/-! Binary decoding by shared prefixes. At level k+1 each node checks
one quadratic equation against its k-bit parent and the next input bit.
A width-n decoder uses 2^(n+1)-2 wires, with no products of n inputs. -/
namespace Uxn.ZK.Proof.Universal.Cpu.Air
open Polynomial

abbrev Tree (R : Type) (n : Nat) := (k : Fin n) → BitVec (k.val+1) → R

namespace Tree
variable {R : Type} {n : Nat}

def honest [Zero R] (root : R) (b : BitVec n) : Tree R n :=
  fun k i => if b.setWidth (k.val+1) = i then root else 0

def parent (root : R) (w : Tree R n) (k : Fin n) (i : BitVec (k.val+1)) : R :=
  if _ : k.val = 0 then root else w ⟨k.val - 1,by omega⟩ (i.setWidth _)

def choose [CommRing R] (x : R) (b : Bool) := if b then x else 1-x

def residuals [CommRing R] (root : R) (a : Lane R n) (w : Tree R n) : List R :=
  (List.finRange n).flatMap fun k => List.ofFn fun j : Fin (2^(k.val+1)) =>
    let i := BitVec.ofFin j
    w k i - parent root w k i * choose (a k) (i.getLsbD k.val)

private theorem vanishing [CommRing R] (root : R) (a : Lane R n) (w : Tree R n) :
    Vanish (residuals root a w) ↔
    ∀ k i, w k i = parent root w k i * choose (a k) (i.getLsbD k.val) := by
  constructor
  · intro h k i
    exact sub_eq_zero.mp (h _ (List.mem_flatMap.mpr
      ⟨k,List.mem_finRange k,List.mem_ofFn.mpr ⟨i.toFin,rfl⟩⟩))
  · intro h x hx
    obtain ⟨k,_,mem⟩ := List.mem_flatMap.mp hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp mem
    exact sub_eq_zero.mpr (h k _)

private theorem parent_honest [Zero R] (root : R) (b : BitVec n)
    (k : Fin n) (i : BitVec (k.val+1)) :
    parent root (honest root b) k i =
      if b.setWidth k.val = i.setWidth k.val then root else 0 := by
  unfold parent honest
  split
  · rename_i h
    rw [if_pos]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    omega
  · have e : k.val - 1 + 1 = k.val := by omega
    exact congrArg (fun j => if b.setWidth j = i.setWidth j then root else 0) e

private theorem split_bits (b : BitVec n) (k : Nat) (i : BitVec (k+1)) :
    b.setWidth (k+1) = i ↔
      b.setWidth k = i.setWidth k ∧ b.getLsbD k = i.getLsbD k := by
  constructor
  · intro h
    subst i
    simp [BitVec.setWidth_setWidth_of_le]
  · rintro ⟨lo,hi⟩
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [BitVec.getLsbD_setWidth,decide_eq_true hj,Bool.true_and]
    by_cases eq : j = k
    · exact eq ▸ hi
    · have lt : j < k := by omega
      have e := congrArg (fun x => BitVec.getLsbD x j) lo
      simpa only [BitVec.getLsbD_setWidth,decide_eq_true lt,Bool.true_and] using e

private theorem honest_node [CommRing R] (root : R) (b : BitVec n)
    (k : Fin n) (i : BitVec (k.val+1)) :
    honest root b k i = parent root (honest root b) k i *
      choose (bits R b k) (i.getLsbD k.val) := by
  rw [parent_honest]
  unfold honest bits choose liftBit
  simp only [split_bits]
  cases b.getLsbD k.val <;> cases i.getLsbD k.val <;> simp

theorem correct [CommRing R] (root : R) (b : BitVec n) (w : Tree R n) :
    Vanish (residuals root (bits R b) w) ↔ w = honest root b := by
  rw [vanishing]
  constructor
  · intro hw
    funext k i
    cases n with
    | zero => exact Fin.elim0 k
    | succ n => induction k using Fin.induction with
      | zero => rw [hw, honest_node]; rfl
      | succ k ih =>
        rw [hw, honest_node]
        congr 1
        simp only [parent,Fin.val_succ,Nat.succ_ne_zero]
        apply ih
  · rintro rfl
    exact honest_node root b

def Bounded [CommRing R] (d : Nat) (w : Tree R[X] n) :=
  ∀ k i, (w k i).natDegree ≤ d

theorem degree [CommRing R] {d : Nat} {root : R[X]} {a : Lane R[X] n} {w : Tree R[X] n}
    (hr : root.natDegree ≤ d) (ha : Air.Bounded d a) (hw : Bounded d w) :
    Quadratic d (residuals root a w) := by
  intro x hx
  obtain ⟨k,_,mem⟩ := List.mem_flatMap.mp hx
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp mem
  refine degree_sub ((hw k _).trans (Nat.le_add_right d d))
    (natDegree_mul_le.trans (Nat.add_le_add ?_ ?_))
  · unfold parent
    split
    · exact hr
    · exact hw _ _
  · unfold choose
    split
    · exact ha _
    · exact degree_sub (by simp) (ha _)

def map {S : Type} (f : R → S) (w : Tree R n) : Tree S n := fun k i => f (w k i)

theorem eval_residuals [CommRing R] (t : R) (root : R[X]) (a : Lane R[X] n)
    (w : Tree R[X] n) :
    (residuals root a w).map (eval t) = residuals (eval t root) (eval t ∘ a) (map (eval t) w) := by
  simp only [residuals,List.map_flatMap,List.map_ofFn,Function.comp_def,eval_sub,eval_mul,
    map,parent,choose,apply_dite (eval t),apply_ite (eval t),eval_one]

end Tree
end Uxn.ZK.Proof.Universal.Cpu.Air

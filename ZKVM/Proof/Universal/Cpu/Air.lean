import ZKVM.Proof.Proximity.Binary
import ZKVM.Proof.Universal.Relations

/-! Shared interface to local AIR gadgets. A residual list is evaluated over
a ring, either the field at an opening or the polynomial ring for a degree
bound. Bit vectors are little endian. -/
namespace Uxn.ZK.Proof.Universal.Cpu.Air
open Polynomial

variable {R : Type} {n : Nat}

abbrev Lane (R : Type) (n : Nat) := Fin n → R

def Vanish [Zero R] (xs : List R) := ∀ x ∈ xs, x = 0

theorem vanish_append [Zero R] {xs ys : List R} :
    Vanish (xs ++ ys) ↔ Vanish xs ∧ Vanish ys := List.forall_mem_append

theorem vanish_ofFn [Zero R] {f : Fin n → R} :
    Vanish (List.ofFn f) ↔ ∀ i, f i = 0 := by
  constructor
  · exact fun h i => h _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  · intro h x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact h i

def liftBit [Zero R] [One R] (b : Bool) : R := if b then 1 else 0

def bits (R : Type) [Zero R] [One R] (b : BitVec n) : Lane R n :=
  fun i => liftBit (b.getLsbD i.val)

def fromBits (bs : Lane Bool n) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn bs)).cast List.length_ofFn

@[simp] theorem get_fromBits (bs : Lane Bool n) (i : Fin n) :
    (fromBits bs).getLsbD i.val = bs i := by
  simp only [fromBits,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD,List.getElem?_ofFn,dif_pos i.isLt,Option.getD_some]

def bitChecks [CommRing R] (a : Lane R n) : List R :=
  List.ofFn fun i => a i * (a i - 1)

theorem bitChecks_correct [Field R] (a : Lane R n) :
    Vanish (bitChecks a) ↔ ∃ x, a = bits R x := by
  classical
  rw [bitChecks,vanish_ofFn]
  constructor
  · intro h
    refine ⟨fromBits (fun i => decide (a i = 1)),?_⟩
    funext i
    simp only [bits,get_fromBits]
    rcases mul_eq_zero.mp (h i) with z|z
    · simp [liftBit,z]
    · simp [liftBit,sub_eq_zero.mp z]
  · rintro ⟨x,rfl⟩ i
    unfold bits liftBit
    split <;> simp

def Bounded [CommRing R] (d : Nat) (p : Lane R[X] n) := ∀ i, (p i).natDegree ≤ d

def Quadratic [CommRing R] (d : Nat) (xs : List R[X]) := ∀ x ∈ xs, x.natDegree ≤ d+d

theorem quadratic_append [CommRing R] {d : Nat} {xs ys : List R[X]} :
    Quadratic d (xs ++ ys) ↔ Quadratic d xs ∧ Quadratic d ys := List.forall_mem_append

theorem degree_sub [CommRing R] {d : Nat} {x y : R[X]}
    (hx : x.natDegree ≤ d) (hy : y.natDegree ≤ d) : (x-y).natDegree ≤ d :=
  (natDegree_sub_le x y).trans (max_le hx hy)

theorem bitChecks_degree [CommRing R] {d : Nat} {p : Lane R[X] n}
    (h : Bounded d p) : Quadratic d (bitChecks p) := by
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact natDegree_mul_le.trans (Nat.add_le_add (h i) (degree_sub (h i) (by simp)))

theorem bitChecks_eval [CommRing R] (t : R) (p : Lane R[X] n) :
    (bitChecks p).map (eval t) = bitChecks (eval t ∘ p) := by
  simp [bitChecks,List.map_ofFn,Function.comp_def]

end Uxn.ZK.Proof.Universal.Cpu.Air

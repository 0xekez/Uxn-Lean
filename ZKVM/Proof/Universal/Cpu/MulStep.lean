import ZKVM.Proof.Universal.Cpu.Add

/-! One column of schoolbook multiplication. A product contributes n
partial-product bits. They are shifted by wiring, then added to the
2n-bit accumulator using one new carry per bit. The accumulator itself
is linear in earlier witnesses and needs no columns. -/
namespace Uxn.ZK.Proof.Universal.Cpu.Air.Mul
open Polynomial Proximity
variable {R : Type} {n : Nat}

structure Stage (R : Type) (n : Nat) where
  term : Lane R n
  carry : Lane R (n+n)

def Stage.map {S : Type} (g : R → S) (w : Stage R n) : Stage S n :=
  ⟨g ∘ w.term,g ∘ w.carry⟩

def Stage.Bounded [CommRing R] (d : Nat) (w : Stage R[X] n) :=
  Air.Bounded d w.term ∧ Air.Bounded d w.carry

def wide (x : BitVec n) := x.setWidth (n+n)

def pad [Zero R] (i : Nat) (x : Lane R n) : Lane R (n+n) := fun j =>
  if h : i ≤ j.val ∧ j.val-i < n then x ⟨j.val-i,h.2⟩ else 0

theorem pad_bits [Zero R] [One R] (i : Nat) (x : BitVec n) :
    pad i (bits R x) = bits R (wide x <<< i) := by
  funext j
  simp only [pad,bits,wide,BitVec.getLsbD_shiftLeft,decide_eq_true j.isLt,Bool.true_and,
    BitVec.getLsbD_setWidth]
  by_cases h : j.val < i
  · simp [h,not_le.mpr h,liftBit]
  · by_cases lt : j.val-i < n
    · simp [h,le_of_not_gt h,lt,liftBit,show j.val-i < n+n by omega]
    · have z := BitVec.getLsbD_of_ge x (j.val-i) (le_of_not_gt lt)
      simp [h,lt,z,liftBit]

theorem pad_degree [CommRing R] {d : Nat} (i : Nat) {x : Lane R[X] n} (h : Bounded d x) :
    Bounded d (pad i x) := by
  intro j
  unfold pad
  split
  · exact h _
  · simp

theorem eval_pad [CommRing R] (t : R) (i : Nat) (x : Lane R[X] n) :
    eval t ∘ pad i x = pad i (eval t ∘ x) := by
  funext j
  simp [pad,apply_dite (eval t)]

def prefixProduct (x y : BitVec n) (i : Nat) :=
  wide x * (((wide y).setWidth i).setWidth (n+n))

def part (x y : BitVec n) (i : Fin n) := if y.getLsbD i.val then x else 0#n

theorem start (x y : BitVec n) : prefixProduct x y 0 = 0 := by
  unfold prefixProduct
  rw [BitVec.of_length_zero (x := (wide y).setWidth 0)]
  simp

theorem finish (x y : BitVec n) : prefixProduct x y n = wide x * wide y := by
  unfold prefixProduct wide
  rw [BitVec.setWidth_setWidth_of_le y (Nat.le_add_right n n),BitVec.setWidth_eq]

theorem next (x y : BitVec n) (i : Fin n) :
    prefixProduct x y (i.val+1) =
      prefixProduct x y i.val + (wide (part x y i) <<< i.val) := by
  unfold prefixProduct
  rw [BitVec.setWidth_setWidth_succ_eq_setWidth_setWidth_add_twoPow,BitVec.mul_add,
    BitVec.and_twoPow]
  have bit : (wide y).getLsbD i.val = y.getLsbD i.val := by
    simp [wide,show i.val < n+n by omega]
  rw [bit]
  unfold part
  cases h : y.getLsbD i.val <;> simp [wide]

def honestStage (f : Binary) (x y : BitVec n) (i : Fin n) : Stage f.K n :=
  ⟨bits f.K (part x y i),Add.honest f (prefixProduct x y i.val)
    (wide (part x y i) <<< i.val) false⟩

def checks [CommRing R] (i : Fin n) (x : Lane R n) (y : R) (acc : Lane R (n+n))
    (w : Stage R n) : List R :=
  (List.ofFn fun j => w.term j - x j * y) ++
    Add.residuals acc (pad i.val w.term) 0 w.carry

def advance [CommRing R] (i : Fin n) (acc : Lane R (n+n)) (w : Stage R n) :=
  Add.output acc (pad i.val w.term) 0 w.carry

theorem checks_exact (f : Binary) (x y : BitVec n) (i : Fin n) (w : Stage f.K n) :
    Vanish (checks i (bits f.K x) (bits f.K y i) (bits f.K (prefixProduct x y i.val)) w) ↔
    w = honestStage f x y i := by
  rw [checks,vanish_append,vanish_ofFn]
  have term : (∀ j, w.term j - bits f.K x j * bits f.K y i = 0) ↔
      w.term = bits f.K (part x y i) := by
    rw [funext_iff]
    unfold part
    cases e : y.getLsbD i.val <;>
      simp only [bits,liftBit,e,Bool.false_eq_true,if_false,if_true,mul_zero,mul_one,
        sub_zero,sub_eq_zero,BitVec.getLsbD_zero]
  rw [term]
  constructor
  · rintro ⟨hw,hc⟩
    rw [hw,pad_bits] at hc
    have eq := (Add.correct f (prefixProduct x y i.val) (wide (part x y i) <<< i.val) false
      w.carry).mp hc
    cases w
    unfold honestStage
    exact congrArg₂ Stage.mk hw eq
  · rintro rfl
    refine ⟨rfl,?_⟩
    simp only [honestStage,pad_bits]
    exact (Add.correct f _ _ false _).mpr rfl

theorem advance_honest (f : Binary) (x y : BitVec n) (i : Fin n) :
    advance i (bits f.K (prefixProduct x y i.val)) (honestStage f x y i) =
      bits f.K (prefixProduct x y (i.val+1)) := by
  simp only [advance,honestStage,pad_bits,next x y i]
  exact Add.sum f _ _ _ ((Add.correct f _ _ false _).mpr rfl)

theorem checks_degree [CommRing R] {d : Nat} (i : Fin n) {x : Lane R[X] n}
    {y : R[X]} {acc : Lane R[X] (n+n)} {w : Stage R[X] n}
    (hx : Bounded d x) (hy : y.natDegree ≤ d) (ha : Bounded d acc) (hw : w.Bounded d) :
    Quadratic d (checks i x y acc w) := by
  rw [checks,quadratic_append]
  refine ⟨?_,Add.degree ha (pad_degree _ hw.1) (by simp) hw.2⟩
  intro v hv
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hv
  exact degree_sub ((hw.1 j).trans (Nat.le_add_right d d))
    (natDegree_mul_le.trans (Nat.add_le_add (hx j) hy))

theorem advance_degree [CommRing R] {d : Nat} (i : Fin n) {acc : Lane R[X] (n+n)}
    {w : Stage R[X] n} (ha : Bounded d acc) (hw : w.Bounded d) :
    Bounded d (advance i acc w) :=
  Add.output_degree ha (pad_degree _ hw.1) (by simp) hw.2

theorem eval_checks [CommRing R] (t : R) (i : Fin n) (x : Lane R[X] n)
    (y : R[X]) (acc : Lane R[X] (n+n)) (w : Stage R[X] n) :
    (checks i x y acc w).map (eval t) =
      checks i (eval t ∘ x) (eval t y) (eval t ∘ acc) (w.map (eval t)) := by
  simp only [checks,List.map_append,List.map_ofFn,Add.eval_residuals,eval_zero,eval_pad]
  simp only [Stage.map,Function.comp_def,eval_sub,eval_mul]

theorem eval_advance [CommRing R] (t : R) (i : Fin n) (acc : Lane R[X] (n+n))
    (w : Stage R[X] n) :
    eval t ∘ advance i acc w = advance i (eval t ∘ acc) (w.map (eval t)) := by
  rw [advance,Add.eval_output,eval_pad,eval_zero]
  rfl

end Uxn.ZK.Proof.Universal.Cpu.Air.Mul

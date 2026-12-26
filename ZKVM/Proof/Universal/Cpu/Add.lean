import ZKVM.Proof.Universal.Cpu.Scan

/-! A width-n adder needs n auxiliary columns, one per carry. XOR is
linear over the binary field, so the output is a linear form in the
inputs and carries. Complementing y and setting carry-in computes x−y
with the unsigned comparison in the outgoing carry. -/
namespace Uxn.ZK.Proof.Universal.Cpu.Air
open Polynomial Proximity

variable {R : Type} {n : Nat}

theorem lift_xor (f : Binary) (x y : Bool) :
    liftBit (R := f.K) (x ^^ y) = liftBit x + liftBit y := by
  cases x <;> cases y <;> simp [liftBit,Binary.cancel]

theorem lift_not (f : Binary) (x : Bool) :
    liftBit (R := f.K) (!x) = 1 - liftBit x := by
  cases x <;> simp [liftBit]

theorem lift_and (f : Binary) (x y : Bool) :
    liftBit (R := f.K) (x && y) = liftBit x * liftBit y := by
  cases x <;> cases y <;> simp [liftBit]

def complement [CommRing R] (x : Lane R n) : Lane R n := fun i => 1 - x i

theorem bits_not (f : Binary) (x : BitVec n) :
    bits f.K (~~~x) = complement (bits f.K x) := by
  funext i
  simp only [bits,complement,BitVec.getLsbD_not,decide_eq_true i.isLt,Bool.true_and,lift_not f]

namespace Add

def step [CommRing R] (x y : Lane R n) (i : Fin n) (c : R) :=
  x i * y i + (x i + y i) * c

def residuals [CommRing R] (x y : Lane R n) (c : R) (w : Lane R n) :=
  Scan.residuals c (step x y) w

def output [CommRing R] (x y : Lane R n) (c : R) (w : Lane R n) : Lane R n :=
  fun i => x i + (y i + Scan.before c w i)

def honest (f : Binary) (x y : BitVec n) (c : Bool) : Lane f.K n :=
  fun i => liftBit (BitVec.carry (i.val+1) x y c)

theorem before (f : Binary) (x y : BitVec n) (c : Bool) (i : Fin n) :
    Scan.before (liftBit c) (honest f x y c) i = liftBit (BitVec.carry i.val x y c) := by
  unfold Scan.before honest
  split
  · rename_i eq
    rw [eq,BitVec.carry_zero]
  · exact congrArg (fun j => liftBit (BitVec.carry j x y c))
      (show i.val - 1 + 1 = i.val by omega)

theorem correct (f : Binary) (x y : BitVec n) (c : Bool) (w : Lane f.K n) :
    Vanish (residuals (bits f.K x) (bits f.K y) (liftBit c) w) ↔ w = honest f x y c := by
  apply Scan.correct
  intro i
  rw [before]
  simp only [honest,bits,step,BitVec.carry_succ]
  cases x.getLsbD i.val <;> cases y.getLsbD i.val <;> cases BitVec.carry i.val x y c <;>
    simp [liftBit,Bool.atLeastTwo,Binary.cancel]

theorem output_honest (f : Binary) (x y : BitVec n) (c : Bool) :
    output (bits f.K x) (bits f.K y) (liftBit c) (honest f x y c) =
    bits f.K (x + y + (BitVec.ofBool c).setWidth n) := by
  funext i
  simp only [output,bits,before,BitVec.getLsbD_add_add_bool i.isLt,lift_xor f]

theorem sum (f : Binary) (x y : BitVec n) (w : Lane f.K n)
    (h : Vanish (residuals (bits f.K x) (bits f.K y) 0 w)) :
    output (bits f.K x) (bits f.K y) 0 w = bits f.K (x+y) := by
  rw [(correct f x y false w).mp h]
  simpa [liftBit] using output_honest f x y false

theorem difference (f : Binary) (x y : BitVec n) (w : Lane f.K n)
    (h : Vanish (residuals (bits f.K x) (complement (bits f.K y)) 1 w)) :
    output (bits f.K x) (complement (bits f.K y)) 1 w = bits f.K (x-y) := by
  rw [← bits_not] at h ⊢
  rw [(correct f x (~~~y) true w).mp h]
  have one : (1#1).setWidth n = 1#n := by apply BitVec.eq_of_toNat_eq; simp
  simpa [liftBit,one,BitVec.sub_eq_add_neg,BitVec.neg_eq_not_add,BitVec.add_assoc] using
    output_honest f x (~~~y) true

theorem less (f : Binary) (x y : BitVec (n+1)) (w : Lane f.K (n+1))
    (h : Vanish (residuals (bits f.K x) (complement (bits f.K y)) 1 w)) :
    1 - w (Fin.last n) = liftBit (x.ult y) := by
  rw [← bits_not] at h
  rw [(correct f x (~~~y) true w).mp h,BitVec.ult_eq_not_carry,lift_not f]
  rfl

theorem degree [CommRing R] {d : Nat} {x y w : Lane R[X] n} {c : R[X]}
    (hx : Bounded d x) (hy : Bounded d y) (hc : c.natDegree ≤ d) (hw : Bounded d w) :
    Quadratic d (residuals x y c w) := by
  apply Scan.degree hc hw
  intro i v hv
  exact degree_add (natDegree_mul_le.trans (Nat.add_le_add (hx i) (hy i)))
    (natDegree_mul_le.trans (Nat.add_le_add (degree_add (hx i) (hy i)) hv))

theorem output_degree [CommRing R] {d : Nat} {x y w : Lane R[X] n} {c : R[X]}
    (hx : Bounded d x) (hy : Bounded d y) (hc : c.natDegree ≤ d) (hw : Bounded d w) :
    Bounded d (output x y c w) :=
  fun i => degree_add (hx i) (degree_add (hy i) (Scan.before_degree hc hw i))

theorem eval_residuals [CommRing R] (t : R) (x y : Lane R[X] n) (c : R[X]) (w : Lane R[X] n) :
    (residuals x y c w).map (eval t) =
      residuals (eval t ∘ x) (eval t ∘ y) (eval t c) (eval t ∘ w) := by
  apply Scan.eval_residuals
  intro i z
  simp [step]

theorem eval_output [CommRing R] (t : R) (x y : Lane R[X] n) (c : R[X]) (w : Lane R[X] n) :
    eval t ∘ output x y c w = output (eval t ∘ x) (eval t ∘ y) (eval t c) (eval t ∘ w) := by
  funext i
  simp only [Function.comp_apply,output,eval_add,Scan.before_map (eval t)]

end Add
end Uxn.ZK.Proof.Universal.Cpu.Air

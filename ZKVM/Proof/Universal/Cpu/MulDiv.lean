import ZKVM.Proof.Universal.Cpu.Quotient

/-! Shared multiplication and division. On MUL the right factor is the
second operand and the remainder is zero. On DIV the right factor and
the remainder are checked advice. The full product enforces the division
identity without integer wraparound. -/
namespace Uxn.ZK.Proof.Universal.Cpu.Air.MulDiv
open Polynomial Proximity
variable {R : Type} {n : Nat}

structure Aux (R : Type) (n : Nat) where
  product : Mul.Columns R n
  plus : Lane R (n+n)
  cmp : Lane R n
  zero : Lane R n
  divideByZero : R

structure Columns (R : Type) (n : Nat) where
  factor : Lane R n
  remainder : Lane R n
  aux : Aux R n

def aux [CommRing R] (div : R) (a q r : Lane R (n+1)) (w : Aux R (n+1)) : List R :=
  Mul.residuals a q w.product ++
  Add.residuals (Mul.output a q w.product) (Mul.pad 0 r) 0 w.plus ++
  Add.residuals r (complement a) 1 w.cmp ++
  ZeroTest.residuals a w.zero ++ [w.divideByZero - div * w.zero (Fin.last n)]

def rules [CommRing R] (div : R) (a b : Lane R (n+1)) (w : Columns R (n+1)) : List R :=
  let p := Mul.output a w.factor w.aux.product
  gate (1-div) w.factor b ++ gate (1-div) w.remainder (fun _ => 0) ++
  gate div (Add.output p (Mul.pad 0 w.remainder) 0 w.aux.plus) (Mul.pad 0 b) ++
  gate w.aux.divideByZero w.factor (fun _ => 0) ++
  [div * (w.aux.cmp (Fin.last n) - w.aux.zero (Fin.last n))]

def residuals [CommRing R] (div : R) (a b : Lane R (n+1)) (w : Columns R (n+1)) :=
  bitChecks w.factor ++ bitChecks w.remainder ++ aux div a w.factor w.remainder w.aux ++ rules div a b w

def honestAux (f : Binary) (div : Bool) (a q r : BitVec n) : Aux f.K n where
  product := Mul.honest f a q
  plus := Add.honest f (Mul.wide a * Mul.wide q) (Mul.wide r) false
  cmp := Add.honest f r (~~~a) true
  zero := ZeroTest.honest f.K a
  divideByZero := liftBit div * liftBit (decide (a = 0))

def cert (f : Binary) (div : Bool) (a q r : BitVec n) : Columns f.K n :=
  ⟨bits f.K q,bits f.K r,honestAux f div a q r⟩

def honest (f : Binary) (div : Bool) (a b : BitVec n) : Columns f.K n :=
  if div then cert f true a (b/a) (b%a) else cert f false a b 0

theorem padded (f : Binary) (x : BitVec n) :
    Mul.pad 0 (bits f.K x) = bits f.K (Mul.wide x) := by
  rw [Mul.pad_bits,BitVec.shiftLeft_zero]

theorem aux_exact (f : Binary) (div : Bool) (a q r : BitVec (n+1)) (w : Aux f.K (n+1)) :
    Vanish (aux (liftBit div) (bits f.K a) (bits f.K q) (bits f.K r) w) ↔
    w = honestAux f div a q r := by
  obtain ⟨p,c,d,z,t⟩ := w
  have shift : Vanish (Add.residuals (bits f.K r) (complement (bits f.K a)) 1 d) ↔
      d = Add.honest f r (~~~a) true := by
    rw [← bits_not]
    exact Add.correct f r (~~~a) true d
  simp only [aux,vanish_append,Mul.correct,padded,shift,ZeroTest.correct]
  have prod := Mul.product f a q _ ((Mul.correct f a q _).mpr rfl)
  have flag := ZeroTest.result a _ ((ZeroTest.correct a (R := f.K) _).mpr rfl)
  constructor
  · rintro ⟨⟨⟨⟨rfl,hc⟩,rfl⟩,rfl⟩,ht⟩
    rw [prod] at hc
    obtain rfl := (Add.correct f _ _ false _).mp hc
    rw [flag] at ht
    obtain rfl := sub_eq_zero.mp (ht _ (List.mem_singleton.mpr rfl))
    rfl
  · intro h
    cases h
    rw [prod,flag]
    exact ⟨⟨⟨⟨rfl,(Add.correct f _ _ false _).mpr rfl⟩,rfl⟩,rfl⟩,by simp [Vanish]⟩

theorem compare (f : Binary) (a r : BitVec (n+1)) :
    Add.honest f r (~~~a) true (Fin.last n) = ZeroTest.honest f.K a (Fin.last n) ↔
    (a ≠ 0 → r < a) := by
  rw [ZeroTest.result a _ ((ZeroTest.correct a _).mpr rfl)]
  change liftBit (R := f.K) (BitVec.carry (n+1) r (~~~a) true) = _ ↔ _
  rw [lift_injective.eq_iff]
  have eq : (!BitVec.carry (n+1) r (~~~a) true) = true ↔ r < a := by
    rw [← BitVec.ult_eq_not_carry,BitVec.ult_iff_lt]
  by_cases za : a = 0
  · subst a
    simp [BitVec.lt_def] at eq
    simp [eq]
  · rw [decide_eq_false za]
    simpa only [Bool.not_eq_true',ne_eq,za,not_false_eq_true,true_implies] using eq

theorem rules_exact (f : Binary) (div : Bool) (a b q r : BitVec (n+1)) :
    Vanish (rules (liftBit div) (bits f.K a) (bits f.K b) (cert f div a q r)) ↔
      q = (if div then b/a else b) ∧ r = (if div then b%a else 0) := by
  have prod := Mul.product f a q _ ((Mul.correct f a q _).mpr rfl)
  have sum := Add.sum f (Mul.wide a * Mul.wide q) (Mul.wide r) _
    ((Add.correct f _ _ false _).mpr rfl)
  simp only [rules,cert,honestAux,vanish_append,gate_iff,prod,padded,sum]
  have z : (fun _ : Fin (n+1) => (0 : f.K)) = bits f.K (0 : BitVec (n+1)) := bits_zero.symm
  rw [z]
  simp only [bits_injective.eq_iff,Vanish,List.forall_mem_singleton]
  cases div
  · simp [liftBit]
  · simp only [if_true,liftBit,sub_self,ne_eq,not_true_eq_false,false_implies,
      one_ne_zero,not_false_eq_true,true_implies,one_mul,true_and,sub_eq_zero]
    rw [← Quotient.unique,compare f]
    by_cases h : a = 0 <;> simp [h,and_assoc]

theorem correct (f : Binary) (div : Bool) (a b : BitVec (n+1)) (w : Columns f.K (n+1)) :
    Vanish (residuals (liftBit div) (bits f.K a) (bits f.K b) w) ↔ w = honest f div a b := by
  simp only [residuals,vanish_append,bitChecks_correct]
  constructor
  · obtain ⟨x,y,t⟩ := w
    rintro ⟨⟨⟨⟨q,rfl⟩,⟨r,rfl⟩⟩,h⟩,ok⟩
    obtain rfl := (aux_exact f div a q r t).mp h
    obtain ⟨rfl,rfl⟩ := (rules_exact f div a b q r).mp ok
    cases div <;> rfl
  · rintro rfl
    cases div <;>
      exact ⟨⟨⟨⟨_,rfl⟩,⟨_,rfl⟩⟩,(aux_exact f _ _ _ _ _).mpr rfl⟩,
        (rules_exact f _ _ _ _ _).mpr ⟨rfl,rfl⟩⟩

end Uxn.ZK.Proof.Universal.Cpu.Air.MulDiv

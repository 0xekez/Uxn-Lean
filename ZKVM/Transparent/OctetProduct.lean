import ZKVM.Proof.Universal.Wide.Evaluation

/-! Reuse the linear map y ↦ z*y for every step of Horner evaluation
with the same challenge. The tower is additive under bitwise XOR. -/
namespace Uxn.ZK.Transparent.OctetProduct
open Proof.Universal.Wide
open Proof.Proximity.Binary

@[inline] private def digit (x : UInt64) (i : UInt64) := (x >>> i).toUInt8
@[inline] private def spread (i : UInt64) (x : UInt8) := x.toUInt64 <<< i

private def Prefix (x u : UInt64) (m : Nat) :=
  ∀ j, u.toNat.testBit j = (decide (j < m) && x.toNat.testBit j)

private theorem extend (x u : UInt64) (m : Nat) (small : m+8 ≤ 64) (h : Prefix x u m) :
    Prefix x (u ^^^ spread m.toUInt64 (digit x m.toUInt64)) (m+8) := by
  have reduce : m.toUInt64.toNat % 64 = m := by
    change m % 2^64 % 64 = m
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  intro j
  simp only [digit,spread,UInt64.toNat_xor,Nat.testBit_xor,h j,UInt64.toNat_shiftLeft,
    UInt8.toNat_toUInt64,UInt64.toNat_toUInt8,UInt64.toNat_shiftRight,reduce,
    Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  by_cases l : j < m
  · simp [l,show j < m+8 by omega,show ¬j ≥ m by omega]
  by_cases hi : j < m+8
  · simp [l,hi,show j < 64 by omega,show j ≥ m by omega,show j-m < 8 by omega,
      show m+(j-m) = j by omega]
  · simp [l,hi,show ¬j-m < 8 by omega]

private theorem octets (x : UInt64) :
    spread 0 (digit x 0) ^^^ spread 8 (digit x 8) ^^^
      spread 16 (digit x 16) ^^^ spread 24 (digit x 24) ^^^
      spread 32 (digit x 32) ^^^ spread 40 (digit x 40) ^^^
      spread 48 (digit x 48) ^^^ spread 56 (digit x 56) = x := by
  have a := extend x 0 0 (by decide) (by intro j; simp)
  rw [UInt64.zero_xor] at a
  have b := extend x _ 8 (by decide) a
  have c := extend x _ 16 (by decide) b
  have d := extend x _ 24 (by decide) c
  have e := extend x _ 32 (by decide) d
  have f := extend x _ 40 (by decide) e
  have g := extend x _ 48 (by decide) f
  have h := extend x _ 56 (by decide) g
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  refine (h i).trans ?_
  by_cases lt : i < 64
  · simp [show i < 56+8 from lt]
  · simp [Nat.testBit_lt_two_pow (x.toNat_lt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt lt)))]

private def place (j : Fin 8) (v : UInt64) : W512 :=
  ⟨if j = 0 then v else 0,if j = 1 then v else 0,if j = 2 then v else 0,if j = 3 then v else 0,
   if j = 4 then v else 0,if j = 5 then v else 0,if j = 6 then v else 0,if j = 7 then v else 0⟩

private theorem place_add (j : Fin 8) (u v : UInt64) :
    (place j u).xor (place j v) = place j (u ^^^ v) := by
  fin_cases j <;> simp [place,W512.xor]

private theorem assemble (v : W512) :
    (((((((place 0 v.x0).xor (place 1 v.x1)).xor (place 2 v.x2)).xor (place 3 v.x3)).xor
      (place 4 v.x4)).xor (place 5 v.x5)).xor (place 6 v.x6)).xor (place 7 v.x7) = v := by
  cases v
  simp [place,W512.xor]

private abbrev F := (Packed.binary (Packed.correct 9)).K
def value (x : W512) : F := x.bits

private theorem add (x y : W512) : value (x.xor y) = value x + value y :=
  W512.xor_eq ..

abbrev Lane := Vector (Vector W512 256) 8
abbrev Map := Vector Lane 8

private def generate (f : Fin 8 → Fin 8 → UInt8 → W512) : Map :=
  Vector.ofFn fun j => Vector.ofFn fun i => Vector.ofFn fun b => f j i b.val.toUInt8

def build (z : W512) : Map :=
  generate fun j i b => z.mul (place j (spread (8*i.val).toUInt64 b))

@[inline] private def entry (t : Lane) (i : Fin 8) (b : UInt8) :=
  t[i.val][b.toNat]'b.toNat_lt

private theorem access (f : Fin 8 → Fin 8 → UInt8 → W512) (j i : Fin 8) (b : UInt8) :
    entry (generate f)[j.val] i b = f j i b := by
  simp only [entry,generate,Vector.getElem_ofFn]
  rw [show b.toNat.toUInt8 = b from UInt8.ofNat_toNat]

private theorem load (x : F) : value (W512.ofBits x) = x :=
  W512.bits_ofBits x

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
private theorem product (x y : W512) : value (x.mul y) = value x * value y := by
  change (x.mul y).bits = (Packed.ops 9).mul x.bits y.bits
  exact W512.mul_eq x y

private theorem entry_eq (z : W512) (j i : Fin 8) (b : UInt8) :
    value (entry (build z)[j.val] i b) =
      value z * value (place j (spread (8*i.val).toUInt64 b)) := by
  rw [build,access,product]

@[inline] private def limb (t : Lane) (v : UInt64) :=
  (((((((entry t 0 (digit v 0)).xor (entry t 1 (digit v 8))).xor (entry t 2 (digit v 16))).xor
    (entry t 3 (digit v 24))).xor (entry t 4 (digit v 32))).xor (entry t 5 (digit v 40))).xor
    (entry t 6 (digit v 48))).xor (entry t 7 (digit v 56))

private theorem scalar (z : W512) (j : Fin 8) (u v : UInt64) :
    value z * value (place j u) + value z * value (place j v) =
      value z * value (place j (u ^^^ v)) := by
  rw [← mul_add,← add,place_add]

set_option exponentiation.threshold 512 in
private theorem limb_eq (z : W512) (j : Fin 8) (v : UInt64) :
    value (limb (build z)[j.val] v) = value z * value (place j v) := by
  simp only [limb,add,entry_eq,scalar]
  exact congrArg (fun x => value z * value (place j x)) (octets v)

def apply (t : @& Map) (v : W512) :=
  (((((((limb t[0] v.x0).xor (limb t[1] v.x1)).xor (limb t[2] v.x2)).xor
    (limb t[3] v.x3)).xor (limb t[4] v.x4)).xor (limb t[5] v.x5)).xor
    (limb t[6] v.x6)).xor (limb t[7] v.x7)

private theorem fold_add (z x y : W512) :
    value z * value x + value z * value y = value z * value (x.xor y) := by
  rw [← mul_add,add]

set_option exponentiation.threshold 512 in
theorem apply_eq (z v : W512) : value (apply (build z) v) = value z * value v := by
  have limbAt (j : Nat) (h : j < 8) (x : UInt64) :
      value (limb ((build z)[j]'h) x) = value z * value (place ⟨j,h⟩ x) :=
    limb_eq z ⟨j,h⟩ x
  simp only [apply,add,limbAt]
  rw [fold_add,fold_add,fold_add,fold_add,fold_add,fold_add,fold_add]
  exact congrArg (fun x => value z * value x) (assemble v)

open Proof.Universal (fold)
open Proof.Universal.Geometry

private def accumulate (t : Map) (xs : List F) :=
  xs.reverse.foldl (fun a (x : F) => (W512.ofBits x).xor (apply t a)) (W512.ofBits (0 : F))

private theorem step (t : Map) (x : F) (xs : List F) :
    accumulate t (x :: xs) = (W512.ofBits x).xor (apply t (accumulate t xs)) := by
  rw [accumulate,List.reverse_cons,List.foldl_append]
  rfl

private theorem sum (z : F) (xs : List F) :
    value (accumulate (build (W512.ofBits z)) xs) = fold z xs := by
  induction xs with
  | nil =>
    rw [fold]
    exact load 0
  | cons x xs ih => rw [step,fold,add,apply_eq,load,load,ih]

@[noinline] private def machine (z : F) : Evaluation z :=
  let t := build (W512.ofBits z)
  ⟨fun xs => value (accumulate t xs), sum z⟩

private abbrev Base (i : Nat) := (Packed.binary (Packed.correct i)).K

private def choose (i : Nat) (z : Base i) (fallback : Evaluation z) : Evaluation z :=
  if eq : i = 9 then by subst i; exact machine z else fallback

variable {c h : Nat} (z : Scalar c h)

@[noinline] def prepare : Evaluation z :=
  choose ((Proof.Proximity.required c 0 (h+1+1)-1).log2+1) z (Evaluation.prepare z)

theorem prepare_eq : prepare z = Evaluation.prepare z := by
  have unique (a b : Evaluation z) : a = b := by
    have e : a.run = b.run := funext fun xs => (a.correct xs).trans (b.correct xs).symm
    cases a
    cases b
    simp only at e
    cases e
    rfl
  exact unique ..

end Uxn.ZK.Transparent.OctetProduct

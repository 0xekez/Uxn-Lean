import ZKVM.Proof.Proximity.WordMul
import ZKVM.Proof.Universal.Normalized

/-! Keep intermediate coefficients in unboxed machine words. The input and
output tables still contain the exact same field elements. Only the field
level selects this implementation. -/
namespace Uxn.ZK.Proof.Universal.Transform
open Geometry Proximity.Binary Proximity.Binary.Packed.Word
open Uxn.ZK.Proof.Additive (Table)
open private both combine separate from ZKVM.Proof.Universal.Normalized

namespace WordColumn

private abbrev F (i : Nat) := (Packed.binary (Packed.correct i)).K

variable {d : Nat}

private inductive Column : Nat → Type where
  | one (x : UInt64) : Column 0
  | pair {d : Nat} (a b : Column d) : Column (d+1)

private def read : {d : Nat} → Tree (F 6) d → Column d
  | _, .one x => .one (UInt64.ofBitVec x)
  | _, .pair a b => .pair (read a) (read b)

private def write : {d : Nat} → Column d → Tree (F 6) d
  | _, .one x => .one x.toBitVec
  | _, .pair a b => .pair (write a) (write b)

private theorem write_read (a : Tree (F 6) d) : write (read a) = a := by
  induction a with
  | one => rfl
  | pair _ _ l r => rw [read, write, l, r]

@[inline] private def mix (x : F 6) (a b : UInt64) : UInt64 :=
  a ^^^ Packed.Word.product (UInt64.ofBitVec x) b

private theorem mix_eq (x : F 6) (a b : UInt64) :
    (mix x a b).toBitVec = BitVec.xor (n := 64) a.toBitVec ((Packed.ops 6).mul x b.toBitVec) := by
  rw [mix,Packed.Word.product_eq,UInt64.toBitVec_xor,m64_eq]
  rfl

private def butterfly (inverse : Bool) : {d : Nat} → Tree (F 6) d → Column d → Column d →
    Column d × Column d
  | _, .one x, .one a, .one b =>
    let v := if inverse then b else b ^^^ a
    let l := mix x a v
    (.one l,.one (if inverse then l ^^^ v else v))
  | _, .pair x y, .pair a b, .pair u v =>
    let left := butterfly inverse x a u
    let right := butterfly inverse y b v
    (.pair left.1 right.1,.pair left.2 right.2)

private theorem butterfly_eq (inv : Bool) (x : Tree (F 6) d) (a b : Column d) :
    (write (butterfly inv x a b).1,write (butterfly inv x a b).2) =
      both (if inv then combine else separate) x (write a) (write b) := by
  induction x with
  | one x =>
    cases a
    cases b
    cases inv <;> simp only [butterfly,write,both,if_true,Bool.false_eq_true,if_false,
      UInt64.toBitVec_xor,mix_eq,combine,separate] <;> rfl
  | pair _ _ l r =>
    cases a
    cases b
    rw [butterfly,write,write,write,write,both,← l,← r]

private def forward : {d : Nat} → Plan (F 6) d → Column d → Column d
  | _, .point, a => a
  | _, .step x _ _ p, .pair a b =>
    let v := butterfly false x a b
    .pair (forward p v.1) (forward p v.2)

private theorem forward_eq (p : Plan (F 6) d) (a : Column d) :
    write (forward p a) = normalizedForward p (write a) := by
  induction p with
  | point => rfl
  | step x _ _ p ih =>
    cases a with
    | pair a b =>
      have eq := butterfly_eq false x a b
      rw [forward,write,ih,ih,write,normalizedForward]
      simp only [Bool.false_eq_true,if_false] at eq
      rw [← eq]

private def inverse (r : F 6) : {d : Nat} → Plan (F 6) d → Column d → Column d → Column d
  | _, .point, .one a, .one b => .one (mix r a (b ^^^ a))
  | _, .step x _ _ p, .pair a b, .pair u v =>
    let w := butterfly true x (inverse r p a u) (inverse r p b v)
    .pair w.1 w.2

private theorem inverse_eq (r : F 6) (p : Plan (F 6) d) (a b : Column d) :
    write (inverse r p a b) = normalizedInverse r p (write a) (write b) := by
  induction p with
  | point =>
    cases a
    cases b
    rw [inverse,write,mix_eq,UInt64.toBitVec_xor]
    rfl
  | step x _ _ p ih =>
    cases b with
    | pair u v =>
      cases a with
      | pair a b =>
        have eq := butterfly_eq true x (inverse r p a u) (inverse r p b v)
        simp only [if_true,ih] at eq
        rw [inverse,write,write,write,normalizedInverse,← eq]

private def freeze (p : Mix (F 6) d) (a b : Tree (F 6) d) : Tree (Tree (F 6) d) 4 :=
  let u := forward p.left (read a)
  let v := forward p.right (read b)
  .build fun j =>
    let t := p.targets.get j
    write (inverse t.2 t.1 u v)

private theorem freeze_eq (p : Mix (F 6) d) (a b : Tree (F 6) d) :
    freeze p a b = normalizedFreeze p a b := by
  simp only [freeze,normalizedFreeze,inverse_eq,forward_eq,write_read]

private structure Algorithm (i : Nat) where
  coefficients : {d : Nat} → Plan (F i) d → Tree (F i) d → Tree (F i) d
  evaluate : {d : Nat} → F i → Plan (F i) d → Tree (F i) d → Tree (F i) d → Tree (F i) d
  all : {d : Nat} → Mix (F i) d → Tree (F i) d → Tree (F i) d → Tree (Tree (F i) d) 4
  coefficients_eq : ∀ {d} p a, coefficients (d := d) p a = normalizedForward p a
  evaluate_eq : ∀ {d} r p a b, evaluate (d := d) r p a b = normalizedInverse r p a b
  all_eq : ∀ {d} p a b, all (d := d) p a b = normalizedFreeze p a b

private def machine : Algorithm 6 where
  coefficients p a := write (forward p (read a))
  evaluate r p a b := write (inverse r p (read a) (read b))
  all := freeze
  coefficients_eq p a := by rw [forward_eq,write_read]
  evaluate_eq r p a b := by rw [inverse_eq,write_read,write_read]
  all_eq := freeze_eq

private def algorithm (i : Nat) : Algorithm i :=
  if h : i = 6 then h.symm ▸ machine
  else ⟨normalizedForward, (fun r p a b => normalizedInverse r p a b), normalizedFreeze,
    fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩

private def select (c h : Nat) :=
  algorithm ((Proximity.required c 0 (h+1+1)-1).log2+1)

end WordColumn

open WordColumn
variable {c h d : Nat}

def wordForward (p : Plan (Scalar c h) d) (a : Tree (Scalar c h) d) : Tree (Scalar c h) d :=
  (select c h).coefficients p a

theorem wordForward_eq (p : Plan (Scalar c h) d) (a : Tree (Scalar c h) d) :
    wordForward p a = normalizedForward p a := (select c h).coefficients_eq p a

def wordInverse (r : Scalar c h) (p : Plan (Scalar c h) d)
    (a b : Tree (Scalar c h) d) : Tree (Scalar c h) d :=
  (select c h).evaluate r p a b

theorem wordInverse_eq (r : Scalar c h) (p : Plan (Scalar c h) d) (a b : Tree (Scalar c h) d) :
    wordInverse r p a b = normalizedInverse r p a b := (select c h).evaluate_eq r p a b

def wordFreeze (p : Mix (Scalar c h) d) (a b : Tree (Scalar c h) d) :
    Tree (Tree (Scalar c h) d) 4 :=
  (select c h).all p a b

theorem wordFreeze_eq (p : Mix (Scalar c h) d) (a b : Tree (Scalar c h) d) :
    wordFreeze p a b = normalizedFreeze p a b := (select c h).all_eq p a b

end Uxn.ZK.Proof.Universal.Transform

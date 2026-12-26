import ZKVM.Proof.Universal.Wide.Factor
import ZKVM.Proof.Universal.WordTransform

/-! A native column kernel for the 512-bit tower. Single-coset and all-coset
transforms share the same internal representation. Other field sizes keep
the existing word implementation. -/
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Uxn.ZK.Proof.Universal.Transform
open Geometry Proximity.Binary Wide
open Uxn.ZK.Proof.Additive (Table)
open private both combine separate from ZKVM.Proof.Universal.Normalized

namespace WideColumn

private abbrev F (i : Nat) := (Packed.binary (Packed.correct i)).K

variable {d : Nat}

private inductive Column : Nat → Type where
  | one (x : W512) : Column 0
  | pair {d : Nat} (a b : Column d) : Column (d+1)

private def read : {d : Nat} → Tree (F 9) d → Column d
  | _, .one x => .one (W512.ofBits x)
  | _, .pair a b => .pair (read a) (read b)

private def write : {d : Nat} → Column d → Tree (F 9) d
  | _, .one x => .one x.bits
  | _, .pair a b => .pair (write a) (write b)

private theorem write_read (a : Tree (F 9) d) : write (read a) = a := by
  induction a with
  | one x => exact congrArg Table.one (W512.bits_ofBits x)
  | pair _ _ l r => rw [read, write, l, r]

@[inline] private def mix (x : F 9) (a b : W512) : W512 :=
  a.xor (W512.factor x b)

private theorem mix_eq (x : F 9) (a b : W512) :
    (mix x a b).bits = BitVec.xor (n := 512) a.bits ((Packed.ops 9).mul x b.bits) := by
  exact (W512.xor_eq a _).trans (congrArg (BitVec.xor a.bits) (W512.factor_eq x b))

private def butterfly (inverse : Bool) : {d : Nat} → Tree (F 9) d → Column d → Column d →
    Column d × Column d
  | _, .one x, .one a, .one b =>
    let v := if inverse then b else b.xor a
    let l := mix x a v
    (.one l,.one (if inverse then l.xor v else v))
  | _, .pair x y, .pair a b, .pair u v =>
    let left := butterfly inverse x a u
    let right := butterfly inverse y b v
    (.pair left.1 right.1,.pair left.2 right.2)

private theorem butterfly_eq (inv : Bool) (x : Tree (F 9) d) (a b : Column d) :
    (write (butterfly inv x a b).1,write (butterfly inv x a b).2) =
      both (if inv then combine else separate) x (write a) (write b) := by
  induction x with
  | one x =>
    cases a
    cases b
    cases inv <;> simp only [butterfly,write,both,if_true,Bool.false_eq_true,if_false,
      W512.xor_eq,mix_eq,combine,separate] <;> rfl
  | pair _ _ l r =>
    cases a
    cases b
    rw [butterfly,write,write,write,write,both,← l,← r]

private def forward : {d : Nat} → Plan (F 9) d → Column d → Column d
  | _, .point, a => a
  | _, .step x _ _ p, .pair a b =>
    let v := butterfly false x a b
    .pair (forward p v.1) (forward p v.2)

private theorem forward_eq (p : Plan (F 9) d) (a : Column d) :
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

private def inverse (r : F 9) : {d : Nat} → Plan (F 9) d → Column d → Column d → Column d
  | _, .point, .one a, .one b => .one (mix r a (b.xor a))
  | _, .step x _ _ p, .pair a b, .pair u v =>
    let w := butterfly true x (inverse r p a u) (inverse r p b v)
    .pair w.1 w.2

private theorem inverse_eq (r : F 9) (p : Plan (F 9) d) (a b : Column d) :
    write (inverse r p a b) = normalizedInverse r p (write a) (write b) := by
  induction p with
  | point =>
    cases a
    cases b
    rw [inverse,write,mix_eq,W512.xor_eq]
    rfl
  | step x _ _ p ih =>
    cases b with
    | pair u v =>
      cases a with
      | pair a b =>
        have eq := butterfly_eq true x (inverse r p a u) (inverse r p b v)
        simp only [if_true,ih] at eq
        rw [inverse,write,write,write,normalizedInverse,← eq]

private def freeze (p : Mix (F 9) d) (a b : Tree (F 9) d) : Tree (Tree (F 9) d) 4 :=
  let u := forward p.left (read a)
  let v := forward p.right (read b)
  .build fun j =>
    let t := p.targets.get j
    write (inverse t.2 t.1 u v)

private theorem freeze_eq (p : Mix (F 9) d) (a b : Tree (F 9) d) :
    freeze p a b = normalizedFreeze p a b := by
  simp only [freeze,normalizedFreeze,inverse_eq,forward_eq,write_read]

private structure Algorithm (i : Nat) where
  coefficients : {d : Nat} → Plan (F i) d → Tree (F i) d → Tree (F i) d
  evaluate : {d : Nat} → F i → Plan (F i) d → Tree (F i) d → Tree (F i) d → Tree (F i) d
  all : {d : Nat} → Mix (F i) d → Tree (F i) d → Tree (F i) d → Tree (Tree (F i) d) 4
  coefficients_eq : ∀ {d} p a, coefficients (d := d) p a = normalizedForward p a
  evaluate_eq : ∀ {d} r p a b, evaluate (d := d) r p a b = normalizedInverse r p a b
  all_eq : ∀ {d} p a b, all (d := d) p a b = normalizedFreeze p a b

private def machine : Algorithm 9 where
  coefficients p a := write (forward p (read a))
  evaluate r p a b := write (inverse r p (read a) (read b))
  all := freeze
  coefficients_eq p a := by rw [forward_eq,write_read]
  evaluate_eq r p a b := by rw [inverse_eq,write_read,write_read]
  all_eq := freeze_eq

private def algorithm (i : Nat) : Algorithm i :=
  if h : i = 9 then h.symm ▸ machine
  else ⟨normalizedForward, (fun r p a b => normalizedInverse r p a b), normalizedFreeze,
    fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩

private def select (c h : Nat) :=
  algorithm ((Proximity.required c 0 (h+1+1)-1).log2+1)

end WideColumn

open WideColumn
variable {c h d : Nat}

private def wideForward (p : Plan (Scalar c h) d) (a : Tree (Scalar c h) d) :
    Tree (Scalar c h) d :=
  if (Proximity.required c 0 (h+1+1)-1).log2+1 = 9 then
    (select c h).coefficients p a
  else wordForward p a

private def wideInverse (r : Scalar c h) (p : Plan (Scalar c h) d)
    (a b : Tree (Scalar c h) d) : Tree (Scalar c h) d :=
  if (Proximity.required c 0 (h+1+1)-1).log2+1 = 9 then
    (select c h).evaluate r p a b
  else wordInverse r p a b

private def wideFreeze (p : Mix (Scalar c h) d) (a b : Tree (Scalar c h) d) :
    Tree (Tree (Scalar c h) d) 4 :=
  if (Proximity.required c 0 (h+1+1)-1).log2+1 = 9 then
    (select c h).all p a b
  else wordFreeze p a b

@[csimp] theorem wideForward_eq : @wordForward = @wideForward := by
  funext c h d p a
  unfold wideForward
  by_cases level : (Proximity.required c 0 (h+1+1)-1).log2+1 = 9
  · erw [if_pos level]
    exact (wordForward_eq p a).trans ((select c h).coefficients_eq p a).symm
  · erw [if_neg level]

@[csimp] theorem wideInverse_eq : @wordInverse = @wideInverse := by
  funext c h d r p a b
  unfold wideInverse
  by_cases level : (Proximity.required c 0 (h+1+1)-1).log2+1 = 9
  · erw [if_pos level]
    exact (wordInverse_eq r p a b).trans ((select c h).evaluate_eq r p a b).symm
  · erw [if_neg level]

@[csimp] theorem wideFreeze_eq : @wordFreeze = @wideFreeze := by
  funext c h d p a b
  unfold wideFreeze
  by_cases level : (Proximity.required c 0 (h+1+1)-1).log2+1 = 9
  · erw [if_pos level]
    exact (wordFreeze_eq p a b).trans ((select c h).all_eq p a b).symm
  · erw [if_neg level]

end Uxn.ZK.Proof.Universal.Transform

import ZKVM.Proof.Universal.Producer.Peripherals.Order

/-! Convert small bit lanes into field columns. The timestamp
comparator scans from the low bit to the high bit, so it requires no
unary representation of either time. -/
namespace Uxn.ZK.Proof.Universal.Producer.Peripherals
open Compute Uxn.ZK.Proof.Stream Arithmetic Cpu.Air
open Uxn.ZK.Proof.Domain (Known)

variable {I : Type} {u : Env I} {f : I → Proximity.Binary} {h k : I → Nat}

abbrev Lanes (u : Env I) (f : I → Proximity.Binary) {h : I → Nat}
    (v : (i : I) → Fin (h i) → (f i).K) := Known u f (fun i => List.ofFn (v i))

theorem attach {a : (i : I) → Fin (h i) → (f i).K}
    {b : (i : I) → Fin (k i) → (f i).K}
    (x : Lanes u f a) (y : Lanes u f b) : Lanes u f (fun i => Fin.append (a i) (b i)) := by
  refine (x.append y).eq fun i => ?_
  rw [List.ofFn_add]
  refine congrArg₂ (· ++ ·) (congrArg List.ofFn ?_) ?_
  · funext j; exact (Fin.append_left (a i) (b i) j).symm
  · simp only [Fin.append_right]

theorem fieldBit {b : I → Bool} (r : Ready u f) (a : Bit u b) :
    Value u f (fun i => liftBit (b i)) := Value.select a r.one r.zero

theorem fieldBits {b : (i : I) → Fin (h i) → Bool}
    (r : Ready u f) (data : Computes u (fun i => List.ofFn (b i))) :
    Lanes u f (fun i => liftBit ∘ b i) := by
  have num : Count u h := data.length.congr fun _ => by simp
  refine Known.ofFn r.width num _ ?_
  intro J z g j access idx
  exact fieldBit (r.pull access) ((data.pull access).lookup j idx)

theorem fixedBits {A : Type} {x : I → A} (r : Ready u f) (v : Fixed u x)
    {n : Nat} (bits : A → Fin n → Bool) :
    Lanes u f (fun i => liftBit ∘ bits (x i)) :=
  fieldBits r (v.compute fun a => List.ofFn (bits a))

theorem byteLane {n : Nat} {x : I → BitVec n} (r : Ready u f) (v : Fixed u x) :
    Lanes u f (fun i => bits (f i).K (x i)) :=
  fixedBits r v (fun a (j : Fin n) => a.getLsbD j.val)

theorem clockLane {x : I → Nat} (r : Ready u f) (v : Digits u h x) :
    Lanes u f (fun i => bits (f i).K (BitVec.ofNat (h i) (x i))) := by
  refine (fieldBits (b := fun i => Routing.bits (h i) (x i)) r v).eq ?_
  intro i
  apply congrArg List.ofFn
  funext j
  simp only [Function.comp_apply,Routing.bits,Cpu.Air.bits,BitVec.getLsbD_ofNat,
    j.isLt,decide_true,Bool.true_and]

private def cmp (x y n : Nat) := decide (x%2^n < y%2^n)

open private digit from ZKVM.Proof.Universal.MemoryAir.Less in
private theorem cmp_next (x y n : Nat) :
    cmp x y (n+1) = if x.testBit n == y.testBit n then cmp x y n else y.testBit n := by
  have := Nat.mod_lt x (Nat.two_pow_pos n)
  have := Nat.mod_lt y (Nat.two_pow_pos n)
  simp only [cmp,digit]
  cases x.testBit n <;> cases y.testBit n <;> simp <;> omega

private theorem compare {x y : I → Nat} (a : Digits u h x) (b : Digits u h y)
    (idx : Count u k) (le : ∀ i, k i ≤ h i) :
    Bit u (fun i => cmp (x i) (y i) (k i)) := by
  refine idx.iterate (fun i t => [cmp (x i) (y i) t]) ?_
    ⟨_,Poly.const 1,fun _ _ _ => le_rfl⟩ ?_
  · simpa [cmp,Nat.mod_one] using Bit.const u false
  intro J z g t access pos lt prev
  let i := fun j => (⟨t j,(lt j).trans_le (le (g j))⟩ : Fin (h (g j)))
  have xb := (a.pull access).lookup i pos
  have yb := (b.pull access).lookup i pos
  refine ((xb.binary yb (· == ·)).ite prev yb).congr fun j => ?_
  simp only [i,Routing.bits,cmp_next]
  exact (apply_ite (fun b : Bool => [b]) _ _ _).symm

theorem timeLess {x y : I → Nat} (r : Ready u f) (a : Digits u h x) (b : Digits u h y) :
    Lanes u f (fun i => MemoryAir.Less.honest (f i).K
      (BitVec.ofNat (h i) (x i)) (BitVec.ofNat (h i) (y i))) := by
  refine Known.ofFn r.width a.size.succ _ ?_
  intro J z g j access idx
  have le : ∀ i, (j i).val ≤ h (g i) := fun i => Nat.le_of_lt_succ (j i).isLt
  refine (fieldBit (r.pull access) (compare (a.pull access) (b.pull access) idx le)).eq ?_
  intro i
  simp only [cmp,MemoryAir.Less.honest,BitVec.toNat_ofNat,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (le i))]

end Uxn.ZK.Proof.Universal.Producer.Peripherals

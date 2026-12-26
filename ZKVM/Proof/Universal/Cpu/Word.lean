import ZKVM.Proof.Universal.Cpu.Add

/-! Zero detection and bitwise logic. The zero detector is a prefix
product of complemented bits. The same detector on XOR tests equality. -/
namespace Uxn.ZK.Proof.Universal.Cpu.Air
open Polynomial Proximity
variable {R : Type} {n : Nat}

theorem lift_injective [Field R] : Function.Injective (liftBit (R := R)) := by
  intro x y
  cases x <;> cases y <;> simp [liftBit]

theorem bits_injective [Field R] : Function.Injective (bits R (n := n)) := by
  intro x y h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact lift_injective (R := R) (congrFun h ⟨i,hi⟩)

theorem bits_zero [Zero R] [One R] : bits R (0#n) = fun _ => 0 := by
  funext i
  simp [bits,liftBit]

theorem bits_xor (f : Binary) (x y : BitVec n) :
    bits f.K (x ^^^ y) = fun i => bits f.K x i + bits f.K y i := by
  funext i
  simp only [bits,BitVec.getLsbD_xor,lift_xor f]

theorem bits_and (f : Binary) (x y : BitVec n) :
    bits f.K (x &&& y) = fun i => bits f.K x i * bits f.K y i := by
  funext i
  simp only [bits,BitVec.getLsbD_and,lift_and f]

theorem bits_or (f : Binary) (x y : BitVec n) :
    bits f.K (x ||| y) = fun i => bits f.K x i + bits f.K y i + bits f.K x i * bits f.K y i := by
  funext i
  simp only [bits,BitVec.getLsbD_or]
  cases x.getLsbD i.val <;> cases y.getLsbD i.val <;> simp [liftBit,Binary.cancel]

def equal [CommRing R] (x y : Lane R n) := List.ofFn fun i => x i - y i

theorem equal_iff [CommRing R] (x y : Lane R n) : Vanish (equal x y) ↔ x = y := by
  rw [equal,vanish_ofFn,funext_iff]
  simp only [sub_eq_zero]

def gate [CommRing R] (s : R) (x y : Lane R n) := List.ofFn fun i => s * (x i - y i)

theorem gate_iff [Field R] (s : R) (x y : Lane R n) :
    Vanish (gate s x y) ↔ (s ≠ 0 → x = y) := by
  rw [gate,vanish_ofFn]
  by_cases h : s = 0
  · simp [h]
  · simp [h,funext_iff,sub_eq_zero]

theorem gate_degree [CommRing R] {d : Nat} {s : R[X]} {x y : Lane R[X] n}
    (hs : s.natDegree ≤ d) (hx : Bounded d x) (hy : Bounded d y) :
    Quadratic d (gate s x y) := by
  intro p hp
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
  exact natDegree_mul_le.trans (Nat.add_le_add hs (degree_sub (hx _) (hy _)))

theorem eval_gate [CommRing R] (t : R) (s : R[X]) (x y : Lane R[X] n) :
    (gate s x y).map (eval t) = gate (eval t s) (eval t ∘ x) (eval t ∘ y) := by
  simp [gate,List.map_ofFn,Function.comp_def]

namespace ZeroTest

def residuals [CommRing R] (x w : Lane R n) :=
  Scan.residuals 1 (fun i z => z * (1 - x i)) w

def honest (R : Type) [Zero R] [One R] (x : BitVec n) : Lane R n :=
  fun i => liftBit (decide (x.setWidth (i.val+1) = 0))

private theorem prev [Zero R] [One R] (x : BitVec n) (i : Fin n) :
    Scan.before 1 (honest R x) i = liftBit (decide (x.setWidth i.val = 0)) := by
  unfold Scan.before
  split
  · rename_i h
    rw [h,BitVec.of_length_zero (x := x.setWidth 0)]
    simp [liftBit]
  · exact congrArg (fun k => liftBit (R := R) (decide (x.setWidth k = 0)))
      (show i.val-1+1 = i.val by omega)

private theorem succ_iff (x : BitVec n) (i : Nat) :
    x.setWidth (i+1) = 0 ↔ x.setWidth i = 0 ∧ x.getLsbD i = false := by
  constructor
  · intro h
    have e := congrArg (BitVec.setWidth i) h
    have b := congrArg (fun z => BitVec.getLsbD z i) h
    exact ⟨by simpa [BitVec.setWidth_setWidth_of_le] using e,by simpa using b⟩
  · rintro ⟨h,b⟩
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    by_cases eq : j = i
    · subst j
      simp [b]
    have lt : j < i := by omega
    have e := congrArg (fun z => BitVec.getLsbD z j) h
    simpa [hj,lt] using e

theorem correct [CommRing R] (x : BitVec n) (w : Lane R n) :
    Vanish (residuals (bits R x) w) ↔ w = honest R x := by
  apply Scan.correct
  intro i
  rw [prev]
  simp only [honest,bits,liftBit,decide_eq_true_eq,succ_iff]
  cases x.getLsbD i.val <;> simp

theorem result [CommRing R] (x : BitVec (n+1)) (w : Lane R (n+1))
    (h : Vanish (residuals (bits R x) w)) :
    w (Fin.last n) = liftBit (decide (x = 0)) := by
  rw [(correct x w).mp h]
  simp only [honest,Fin.val_last,BitVec.setWidth_eq]

theorem degree [CommRing R] {d : Nat} {x w : Lane R[X] n} (hx : Bounded d x)
    (hw : Bounded d w) : Quadratic d (residuals x w) := by
  apply Scan.degree (by simp) hw
  intro i c hc
  exact natDegree_mul_le.trans (Nat.add_le_add hc (degree_sub (by simp) (hx _)))

theorem eval_residuals [CommRing R] (t : R) (x w : Lane R[X] n) :
    (residuals x w).map (eval t) = residuals (eval t ∘ x) (eval t ∘ w) := by
  unfold residuals
  rw [Scan.eval_residuals (next := fun i z => z * (1 - eval t (x i))) _ _ _,eval_one]
  · rfl
  · intros; simp

end ZeroTest
end Uxn.ZK.Proof.Universal.Cpu.Air

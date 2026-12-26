import ZKVM.Proof.Universal.Cpu.Air

/-!
Little-endian unsigned comparison. At the first unequal bit seen from
the top, the order is fixed. Equivalently, carry a decision from low to
high and overwrite it when the bits differ. In characteristic two, the
equality flag for two bits is linear.
-/
namespace Uxn.ZK.Proof.Universal.MemoryAir.Less
open Cpu.Air Polynomial Proximity
variable {R : Type} {n d : Nat}

def step [CommRing R] (x y prev : R) : R :=
  (1-x)*y + (1-(x+y))*prev

def residuals [CommRing R] (x y : Lane R n) (w : Lane R (n+1)) : List R :=
  w 0 :: List.ofFn fun i : Fin n =>
    w i.succ - step (x i) (y i) (w i.castSucc)

def honest (R : Type) [Zero R] [One R] (x y : BitVec n) : Lane R (n+1) :=
  fun i => liftBit (decide (x.toNat % 2^i.val < y.toNat % 2^i.val))

theorem last [Zero R] [One R] (x y : BitVec n) :
    honest R x y (Fin.last n) = liftBit (decide (x.toNat < y.toNat)) := by
  simp only [honest,Fin.val_last,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt]

private theorem digit (x i : Nat) :
    x % 2^(i+1) = x % 2^i + (if x.testBit i then 2^i else 0) := by
  rw [Nat.mod_pow_succ,Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : x / 2^i % 2 = 1
  · simp [h]
  · have : x / 2^i % 2 = 0 := by omega
    simp [this]

private theorem update (f : Binary) (x y : BitVec n) (i : Fin n) :
    honest f.K x y i.succ =
      step (bits f.K x i) (bits f.K y i) (honest f.K x y i.castSucc) := by
  have hx := Nat.mod_lt x.toNat (Nat.two_pow_pos i.val)
  have hy := Nat.mod_lt y.toNat (Nat.two_pow_pos i.val)
  simp only [honest,Fin.val_succ,Fin.val_castSucc,digit,bits,BitVec.getLsbD]
  cases x.toNat.testBit i.val <;> cases y.toNat.testBit i.val <;>
    simp [step,liftBit,f.cancel]
  all_goals omega

theorem correct (f : Binary) (x y : BitVec n) (w : Lane f.K (n+1)) :
    Vanish (residuals (bits f.K x) (bits f.K y) w) ↔ w = honest f.K x y := by
  have eq : Vanish (residuals (bits f.K x) (bits f.K y) w) ↔
      w 0 = 0 ∧ ∀ i : Fin n, w i.succ =
        step (bits f.K x i) (bits f.K y i) (w i.castSucc) := by
    rw [residuals,Vanish,List.forall_mem_cons,← Vanish,vanish_ofFn]
    simp only [sub_eq_zero]
  rw [eq]
  constructor
  · rintro ⟨base,next⟩
    funext i
    induction i using Fin.induction with
    | zero => simp [base,honest,liftBit,Nat.mod_one]
    | succ i ih => rw [next,ih,update]
  · rintro rfl
    exact ⟨by simp [honest,liftBit,Nat.mod_one],update f x y⟩

theorem degree [CommRing R] {x y : Lane R[X] n} {w : Lane R[X] (n+1)}
    (hx : Bounded d x) (hy : Bounded d y) (hw : Bounded d w) :
    Quadratic d (residuals x y w) := by
  intro t mem
  rcases List.mem_cons.mp mem with rfl|mem
  · exact (hw _).trans (Nat.le_add_right ..)
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
  refine degree_sub ((hw _).trans (Nat.le_add_right ..)) (natDegree_add_le _ _ |>.trans ?_)
  exact max_le
    (natDegree_mul_le.trans (Nat.add_le_add (degree_sub (by simp) (hx i)) (hy i)))
    (natDegree_mul_le.trans (Nat.add_le_add
      (degree_sub (by simp) ((natDegree_add_le _ _).trans (max_le (hx i) (hy i)))) (hw _)))

theorem eval_residuals [CommRing R] (t : R) (x y : Lane R[X] n) (w : Lane R[X] (n+1)) :
    (residuals x y w).map (eval t) = residuals (eval t ∘ x) (eval t ∘ y) (eval t ∘ w) := by
  simp [residuals,step,List.map_ofFn,Function.comp_def]

end Uxn.ZK.Proof.Universal.MemoryAir.Less

import ZKVM.Proof.Universal.Adjacent.Order

/-!
Public selectors for same-row and consecutive-row wiring. Every genuine
successor pair is tested on the unique translation for its carry.
There is no wraparound constraint on the last row. The formulas also
work for a one-row table, where both boundary selectors are constant.
-/
namespace Uxn.ZK.Proof.Universal.Adjacent
open Proximity Geometry Constraint Polynomial
variable {h : Nat}

instance (n i : Nat) : Decidable (Turns n i) := by unfold Turns; infer_instance

def selector (c h k : Nat) (target : Row h) : Scalar c h → Scalar c h :=
  prefixValue (subspace c 0 (h+1)) (outside c 0 (h+1)) k target

def first (c h : Nat) : Scalar c h → Scalar c h := selector c h h (fun _ => false)
def last (c h : Nat) : Scalar c h → Scalar c h := selector c h h (fun _ => true)

def carry (c : Nat) (i : Fin h) : Scalar c h → Scalar c h :=
  selector c h (i.val+1) (slots h i.castSucc)

theorem selector_point (c h k : Nat) (target a : Row h) :
    selector c h k target ((grid c (slots h)).privatePoint a) =
      if Match k target a then 1 else 0 :=
  prefix_point (subspace c 0 (h+1)) (outside c 0 (h+1)) k target a

theorem selector_poly (c h k : Nat) (target : Row h) :
    ∃ p : (Scalar c h)[X], p.natDegree < 2^h ∧ ∀ x, selector c h k target x = p.eval x :=
  prefix_poly (subspace c 0 (h+1)) (outside c 0 (h+1)) k target

theorem first_poly (c h : Nat) :
    ∃ p : (Scalar c h)[X], p.natDegree < 2^h ∧ ∀ x, first c h x = p.eval x :=
  selector_poly ..

theorem last_poly (c h : Nat) :
    ∃ p : (Scalar c h)[X], p.natDegree < 2^h ∧ ∀ x, last c h x = p.eval x :=
  selector_poly ..

theorem carry_poly (c : Nat) (i : Fin h) :
    ∃ p : (Scalar c h)[X], p.natDegree < 2^h ∧ ∀ x, carry c i x = p.eval x :=
  selector_poly ..

theorem full_iff (a b : Row h) : Match h b a ↔ a = b :=
  ⟨fun ok => funext fun i => ok _ i.isLt,fun eq _ _ => congrFun eq _⟩

def start (h : Nat) : Fin (2^h) := ⟨0,Nat.two_pow_pos _⟩
def stop (h : Nat) : Fin (2^h) := ⟨2^h-1,by have := Nat.two_pow_pos h; omega⟩

theorem row_start (h : Nat) : row h (start h) = (fun _ => false) := by
  funext i
  exact Nat.zero_testBit i.val

theorem row_stop (h : Nat) : row h (stop h) = (fun _ => true) := by
  funext i
  exact (Nat.testBit_two_pow_sub_one h i.val).trans (decide_eq_true i.isLt)

theorem first_point (c : Nat) (n : Fin (2^h)) :
    first c h ((grid c (slots h)).privatePoint (row h n)) = if n = start h then 1 else 0 := by
  rw [first,selector_point]
  simp only [full_iff,← row_start h,(row_injective h).eq_iff]

theorem last_point (c : Nat) (n : Fin (2^h)) :
    last c h ((grid c (slots h)).privatePoint (row h n)) = if n = stop h then 1 else 0 := by
  rw [last,selector_point]
  simp only [full_iff,← row_stop h,(row_injective h).eq_iff]

theorem carry_point (c : Nat) (n : Fin (2^h)) (i : Fin h) :
    carry c i ((grid c (slots h)).privatePoint (row h n)) =
      if Turns n.val i.val then 1 else 0 := by
  rw [carry,selector_point]
  simp only [match_iff]

theorem first_iff (c : Nat) (residual : Row h → Scalar c h) :
    (∀ a, first c h ((grid c (slots h)).privatePoint a) * residual a = 0) ↔
      residual (row h (start h)) = 0 := by
  constructor
  · intro ok
    simpa [first_point] using ok (row h (start h))
  · intro ok a
    obtain ⟨n,rfl⟩ := (order h).surjective a
    change first c h ((grid c (slots h)).privatePoint (row h n)) * residual (row h n) = 0
    rw [first_point]
    split
    · subst n; rw [ok,mul_zero]
    · rw [zero_mul]

theorem last_iff (c : Nat) (residual : Row h → Scalar c h) :
    (∀ a, last c h ((grid c (slots h)).privatePoint a) * residual a = 0) ↔
      residual (row h (stop h)) = 0 := by
  constructor
  · intro ok
    simpa [last_point] using ok (row h (stop h))
  · intro ok a
    obtain ⟨n,rfl⟩ := (order h).surjective a
    change last c h ((grid c (slots h)).privatePoint (row h n)) * residual (row h n) = 0
    rw [last_point]
    split
    · subst n; rw [ok,mul_zero]
    · rw [zero_mul]

theorem gated_iff (c : Nat) (residual : Row h → Row h → Scalar c h) :
    (∀ (i : Fin h) a, carry c i ((grid c (slots h)).privatePoint a) *
      residual a ((grid c (slots h)).source i.succ a) = 0) ↔
    ∀ (n : Fin (2^h)) (next : n.val+1 < 2^h), residual (row h n) (row h ⟨n.val+1,next⟩) = 0 := by
  constructor
  · intro ok n next
    obtain ⟨i,turn⟩ := exists_turn n next
    have check := ok i (row h n)
    rw [carry_point,if_pos turn,one_mul,source_next c n i turn] at check
    exact check
  · intro ok i a
    obtain ⟨n,rfl⟩ := (order h).surjective a
    change carry c i ((grid c (slots h)).privatePoint (row h n)) *
      residual (row h n) ((grid c (slots h)).source i.succ (row h n)) = 0
    rw [carry_point]
    split
    · next turn => rw [source_next c n i turn,ok,mul_zero]
    · rw [zero_mul]

theorem adjacent_iff (c : Nat) (out input : Row h → Scalar c h) :
    (∀ (i : Fin h) a, carry c i ((grid c (slots h)).privatePoint a) *
      (out a - input ((grid c (slots h)).source i.succ a)) = 0) ↔
    ∀ (n : Fin (2^h)) (next : n.val+1 < 2^h), out (row h n) = input (row h ⟨n.val+1,next⟩) := by
  simpa only [sub_eq_zero] using gated_iff c (fun a b => out a - input b)

end Uxn.ZK.Proof.Universal.Adjacent

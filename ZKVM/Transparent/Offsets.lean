import ZKVM.Proof.Universal.Normalized

/-! Cache a binary linear function in windows of eight bits. A projection
with m address bits retains at most 256 * ceil(m/8) field elements.
The smaller tables are shared by every lookup on the same FRI level. -/
namespace Uxn.ZK.Transparent.Offsets
open Proof.Proximity Proof.Universal
open Proof.Additive (Table)
open private Transform.linearTree Transform.linearTree_eq from ZKVM.Proof.Universal.Normalized

variable {m : Nat} {f : Binary}

private def part (a : Nat) (i : VectorBits m) : VectorBits 8 :=
  fun j => if h : a+j.val < m then i ⟨_,h⟩ else false

private def place (m a : Nat) (x : VectorBits 8) : VectorBits m :=
  fun j => if h : a ≤ j.val ∧ j.val < a+8 then x ⟨j.val-a,by omega⟩ else false

private def first (a : Nat) (i : VectorBits m) : VectorBits m :=
  fun j => if j.val < a then i j else false

private theorem extend (a : Nat) (i : VectorBits m) :
    xorBits (first a i) (place m a (part a i)) = first (a+8) i := by
  funext j
  by_cases l : j.val < a
  · simp [first,xorBits,place,l,show j.val < a+8 by omega,show ¬a ≤ j.val by omega]
  by_cases r : j.val < a+8
  · simp [first,xorBits,place,part,l,r,le_of_not_gt l,Nat.add_sub_of_le (le_of_not_gt l),j.isLt]
  · simp [first,xorBits,place,l,r]

private theorem linear (m a : Nat) (x y : VectorBits 8) :
    place m a (xorBits x y) = xorBits (place m a x) (place m a y) := by
  funext j
  by_cases e : a ≤ j.val ∧ j.val < a+8 <;> simp [place,xorBits,e]

variable (g : VectorBits m → f.K)

private def build : Nat → List (Table f.K 8)
  | 0 => []
  | n+1 => Transform.linearTree 0 (g ∘ place m (8*n)) :: build n

private def sum (i : VectorBits m) : Nat → List (Table f.K 8) → f.K
  | n+1, b::bs => sum i n bs + b.get (part (8*n) i)
  | _, _ => 0

private theorem correct (add : ∀ x y, g (xorBits x y) = g x + g y) (i : VectorBits m) (n : Nat) :
    sum (f := f) i n (build g n) = g (first (8*n) i) := by
  induction n with
  | zero =>
    have zero : xorBits (first (8*0) i) (first (8*0) i) = first (8*0) i := by
      funext j; simp [first,xorBits]
    have e := add (first (8*0) i) (first (8*0) i)
    rw [zero] at e
    exact add_left_cancel (show _ + 0 = _ by rw [add_zero]; exact e)
  | succ n ih =>
    have law (x y : VectorBits 8) :
        (g ∘ place m (8*n)) (xorBits x y) =
          (g ∘ place m (8*n)) x + (g ∘ place m (8*n)) y := by
      rw [Function.comp_apply,linear,add]; rfl
    rw [build,sum,ih,Transform.linearTree_eq 0 _ law,Table.get_build,add_zero,
        Function.comp_apply,← add,extend,Nat.mul_succ]

def windows (m : Nat) := (m+7)/8

@[noinline] def prepare := build g (windows m)

def get (xs : List (Table f.K 8)) (i : VectorBits m) := sum (f := f) i (windows m) xs

theorem size : (prepare g).length = windows m := by
  unfold prepare
  generalize windows m = n
  induction n with
  | zero => rfl
  | succ _ ih => rw [build,List.length_cons,ih]

theorem storage : 256*(prepare g).length ≤ 32*m+224 := by
  rw [size,windows]
  omega

theorem get_prepare (add : ∀ x y, g (xorBits x y) = g x + g y) (i : VectorBits m) :
    get (f := f) (prepare g) i = g i := by
  rw [get,prepare,correct g add]
  apply congrArg g
  funext j
  exact if_pos (by unfold windows; omega)

end Uxn.ZK.Transparent.Offsets

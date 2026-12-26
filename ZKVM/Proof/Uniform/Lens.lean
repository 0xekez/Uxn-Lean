import ZKVM.Proof.View.Tapes

/-!
Treat a group of coordinates of a finite tape as one value. The
three lens laws allow a whole group to be exchanged or permuted
while keeping the remaining coordinates fixed.
-/
namespace Uxn.ZK.Proof.Uniform

structure Lens (X A : Type) where
  get : X → A
  put : X → A → X
  get_put : ∀ x a, get (put x a) = a
  put_get : ∀ x, put x (get x) = x
  put_put : ∀ x a b, put (put x a) b = put x b

namespace Lens
attribute [simp] get_put put_get put_put
variable {X Y A B : Type} (p : Lens X A)

def map (e : A ≃ B) : Lens X B where
  get x := e (p.get x)
  put x b := p.put x (e.symm b)
  get_put := by simp
  put_get := by simp
  put_put := by simp

def first (Y : Type) : Lens (X × Y) A where
  get x := p.get x.1
  put x a := (p.put x.1 a,x.2)
  get_put := by simp
  put_get := by simp
  put_put := by simp

def second (Y : Type) : Lens (Y × X) A where
  get x := p.get x.2
  put x a := (x.1,p.put x.2 a)
  get_put := by simp
  put_get := by simp
  put_put := by simp

/-- Choosing the permutation from coordinates outside the lens
is permitted. The inverse makes the same choice. -/
def permute (f : X → Equiv.Perm A) (stable : ∀ x a, f (p.put x a) = f x) : Equiv.Perm X where
  toFun x := p.put x (f x (p.get x))
  invFun x := p.put x ((f x).symm (p.get x))
  left_inv := by intro x; simp [stable]
  right_inv := by intro x; simp [stable]

def exchange (q : Lens Y A) : Equiv.Perm (X × Y) where
  toFun x := (p.put x.1 (q.get x.2),q.put x.2 (p.get x.1))
  invFun x := (p.put x.1 (q.get x.2),q.put x.2 (p.get x.1))
  left_inv := by intro x; simp
  right_inv := by intro x; simp

def swap : Equiv.Perm (X × A) where
  toFun x := (p.put x.1 x.2,p.get x.1)
  invFun x := (p.put x.1 x.2,p.get x.1)
  left_inv := by intro x; simp
  right_inv := by intro x; simp

end Lens

open Proximity

def tape {m : Nat} (x : VectorBits m) : Coins := fun i =>
  if h : i < m then x ⟨i,h⟩ else false

variable {I : Type} {m : Nat} (loc : I → Nat) (inj : Function.Injective loc)
    (room : ∀ i, loc i < m)

open scoped Classical in
noncomputable def coordinates (inj : Function.Injective loc) (room : ∀ i, loc i < m) :
    Lens (VectorBits m) (I → Bool) where
  get x i := tape x (loc i)
  put x a k := if h : ∃ i, loc i = k.val then a h.choose else x k
  get_put x a := by
    funext i
    have mem : ∃ j, loc j = loc i := ⟨i,rfl⟩
    simp only [tape,dif_pos (room i),dif_pos mem,inj mem.choose_spec]
  put_get x := by
    funext k
    split
    · next h => simp [tape,h.choose_spec,k.isLt]
    · rfl
  put_put x a b := by funext k; split <;> first | rfl | (dsimp only; rw [dif_neg (by assumption)])

theorem unchanged (x : VectorBits m) (a : I → Bool) {j : Nat} (out : ∀ i, loc i ≠ j) :
    tape ((coordinates loc inj room).put x a) j = tape x j := by
  unfold tape
  split
  · simp only [coordinates,dif_neg (show ¬∃ i, loc i = j from fun ⟨i,h⟩ => out i h)]
  · rfl

end Uxn.ZK.Proof.Uniform

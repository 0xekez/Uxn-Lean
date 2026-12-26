import ZKVM.Proof.Constraint.Layout

/-!
An explicit binary tree of symbols. Each recursive transform
constructs two smaller tables once and stores their values. A later
lookup follows one branch per address bit.
-/
namespace Uxn.ZK.Proof.Additive
open Proximity

inductive Table (α : Type) : Nat → Type where
  | one (x : α) : Table α 0
  | pair {d : Nat} (lo hi : Table α d) : Table α (d+1)

namespace Table
variable {α : Type} {d : Nat}

def get : {d : Nat} → Table α d → VectorBits d → α
  | 0, .one x, _ => x
  | _+1, .pair lo hi, i =>
    (if i 0 then hi else lo).get (Fin.tail (α := fun _ => Bool) i)

def build : {d : Nat} → (VectorBits d → α) → Table α d
  | 0, f => .one (f Fin.elim0)
  | _+1, f => .pair (build fun i => f (Cube.push false i)) (build fun i => f (Cube.push true i))

theorem get_pair (lo hi : Table α d) (b : Bool) (i : VectorBits d) :
    (pair lo hi).get (Cube.push b i) = (if b then hi else lo).get i := by
  simp [get,Cube.push]

@[simp] theorem get_build (f : VectorBits d → α) (i : VectorBits d) :
    (build f).get i = f i := by
  induction d with
  | zero => exact congrArg f (Subsingleton.elim _ _)
  | succ d ih =>
    obtain ⟨⟨b,x⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (d+1) => Bool)).surjective i
    change (build f).get (Cube.push b x) = f _
    rw [build,get_pair]
    cases b <;> exact ih _ _

end Table

variable {f : Binary} {d : Nat}

def values (u : Cube f d) (c : f.K) (i : VectorBits d) := u.point i + c

theorem values_inj (u : Cube f d) (c : f.K) : Function.Injective (values u c) :=
  fun _ _ eq => u.inj (add_right_cancel eq)

open Polynomial

def Represents (u : Cube f d) (c : f.K) (v : Table f.K d) (p : f.K[X]) :=
  ∀ i, v.get i = p.eval (values u c i)

theorem represent (u : Cube f d) (c : f.K) (v : Table f.K d) :
    ∃ p : f.K[X], p.natDegree < 2^d ∧ Represents u c v p := by
  obtain ⟨p,deg,eq⟩ := Constraint.interpolate (values_inj u c)
    (by rw [Cube.card_bits]; exact Nat.two_pow_pos _) v.get
  exact ⟨p,by rwa [Cube.card_bits] at deg,fun i => (eq i).symm⟩

end Uxn.ZK.Proof.Additive

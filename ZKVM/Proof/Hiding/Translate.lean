import ZKVM.Proof.Additive.Entropy

/-!
A table is exactly its vector of evaluations. Transport coordinate
permutations through this equivalence, so a change of randomness
acts on the actual input to the additive transforms.
-/
namespace Uxn.ZK.Proof.Hiding
open Uxn.ZK.Proof.Additive Proximity Polynomial

variable {α : Type} {d : Nat}

theorem rebuild (a : Additive.Table α d) : Table.build a.get = a := by
  induction a with
  | one => rfl
  | pair lo hi ih jh =>
    rw [Table.build]
    simp only [Table.get_pair,Bool.false_eq_true,if_false,if_true,ih,jh]

def entries : Additive.Table α d ≃ (VectorBits d → α) where
  toFun := Table.get
  invFun := Table.build
  left_inv := rebuild
  right_inv w := funext (Table.get_build w)

def change (e : VectorBits d → Equiv.Perm α) : Equiv.Perm (Additive.Table α d) :=
  entries.trans ((Equiv.piCongrRight e).trans entries.symm)

theorem changed (e : VectorBits d → Equiv.Perm α) (a : Additive.Table α d) (i : VectorBits d) :
    (change e a).get i = e i (a.get i) :=
  Table.get_build _ _

variable {f : Binary} (u : Cube f d) (x : f.K) (q : f.K[X])

def move : Equiv.Perm (Additive.Table f.K d) :=
  change fun i => Equiv.addRight (q.eval (values u x i))

theorem moved (a : Additive.Table f.K d) (i : VectorBits d) :
    (move u x q a).get i = a.get i + q.eval (values u x i) := changed _ _ _

variable {u x q} {y : f.K} {a b : Additive.Table f.K d}

theorem shift (sep : Apart u x y) (small : q.natDegree < 2*2^d)
    (t : f.K) (i : VectorBits d) :
    (Additive.extend u x y (move u x q a) (move u y q b) t).get i =
      (Additive.extend u x y a b t).get i + q.eval (values u t i) := by
  obtain ⟨p,ok,all⟩ := extension a b sep
  have both : Both u x y (move u x q a) (move u y q b) (p+q) := by
    refine ⟨(natDegree_add_le ..).trans_lt (max_lt ok.1 small),fun j => ?_,fun j => ?_⟩
    · rw [moved,ok.2.1,eval_add]
    · rw [moved,ok.2.2,eval_add]
  rw [extend_correct sep both,all,eval_add]

end Uxn.ZK.Proof.Hiding

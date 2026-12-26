import ZKVM.Proof.Universal.Privacy.Circuit
import ZKVM.Proof.Universal.Random
import ZKVM.Proof.Uniform.Lens

/-!
The mask coordinates on the actual finite producer tape. The lens reads
the same blocks as Circuit.random, and replacing the masks leaves every
subsequent coordinate, including the salts, untouched.
-/
namespace Uxn.ZK.Proof.Universal.Privacy
open Geometry Proximity Uniform
open Uxn.ZK.Proof.Additive (Table)
open Uxn.ZK.Proof.Additive.Entropy (digit digit_lt digit_inj)

def maskBits (c h k s : Nat) := (k+s+2)*2^h*(FieldAt c h).width

abbrev Index (c h k s : Nat) := Fin (k+s+2) × Row h × Fin (FieldAt c h).width

variable {c h k l s n m : Nat}

private def pair (α : Type) : α × α ≃ (Fin 2 → α) where
  toFun x i := if i = 0 then x.1 else x.2
  invFun f := (f 0,f 1)
  left_inv x := by simp
  right_inv f := by
    funext i
    fin_cases i <;> simp

def blocks : Masks c h k s ≃ CoinsAt c h (k+s+2) :=
  ((Fin.appendEquiv k s).prodCongr (pair _)).trans (Fin.appendEquiv (k+s) 2)

def load (d : Index c h k s → Bool) (j : Fin (k+s+2)) : Cells c h :=
  Table.build fun i => (FieldAt c h).encode fun p => d (j,i,p)

def codec (c h k s : Nat) : (Index c h k s → Bool) ≃ CoinsAt c h (k+s+2) where
  toFun := load
  invFun x i := (FieldAt c h).encode.symm ((x i.1).get i.2.1) i.2.2
  left_inv d := by
    funext i
    obtain ⟨j,i,p⟩ := i
    simp [load]
  right_inv x := by
    funext j
    simp only [load,Equiv.apply_symm_apply]
    exact Hiding.rebuild (x j)

def address (i : Index c h k s) :=
  digit (i.1.val * 2^h + Circuit.rowIndex i.2.1) (FieldAt c h).width i.2.2

theorem address_lt (i : Index c h k s) : address i < maskBits c h k s := by
  apply digit_lt
  exact digit_lt i.1.isLt ⟨Circuit.rowIndex i.2.1,Circuit.rowIndex_lt i.2.1⟩

theorem address_inj : Function.Injective (@address c h k s) := by
  rintro ⟨a,i,p⟩ ⟨b,j,q⟩ eq
  obtain ⟨ab,rfl⟩ := digit_inj eq
  let idx (r : Row h) : Fin (2^h) := ⟨Circuit.rowIndex r,Circuit.rowIndex_lt r⟩
  have digits : digit a.val _ (idx i) = digit b.val _ (idx j) := ab
  obtain ⟨same,rows⟩ := digit_inj digits
  obtain rfl := Fin.ext same
  obtain rfl : i = j := Circuit.rowIndex_inj (congrArg Fin.val rows)
  rfl

noncomputable def masks (room : maskBits c h k s ≤ m) :
    Lens (VectorBits m) (Masks c h k s) :=
  (coordinates address address_inj (fun i => (address_lt i).trans_le room)).map
    ((codec c h k s).trans blocks.symm)

theorem unchanged_after (room : maskBits c h k s ≤ m) (x : VectorBits m)
    (r : Masks c h k s) {j : Nat} (out : maskBits c h k s ≤ j) :
    tape ((masks room).put x r) j = tape x j :=
  unchanged address address_inj (fun i => (address_lt i).trans_le room) x
    ((codec c h k s).symm (blocks r)) (fun i => Nat.ne_of_lt ((address_lt i).trans_le out))

theorem masks_read (n : Nat) (room : maskBits c h (k+l) s ≤ m) (x : VectorBits m) :
    (masks room).get x = (coins (Circuit.random n c h k l s (tape x))).1 := by
  apply blocks.injective
  change blocks (blocks.symm (load (fun i => tape x (address i)))) = _
  rw [Equiv.apply_symm_apply]
  funext j
  simp only [blocks,Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map,Fin.appendEquiv_apply]
  cases j using Fin.addCases with
  | left i =>
    rw [Fin.append_left]
    cases i using Fin.addCases with
    | left j =>
      rw [Fin.appendEquiv_apply,Fin.append_left]
      let r := Circuit.random n c h k l s (tape x)
      change _ = Fin.append r.base r.aux j
      cases j using Fin.addCases with
      | left => rw [Fin.append_left]; rfl
      | right => rw [Fin.append_right]; rfl
    | right => rw [Fin.appendEquiv_apply,Fin.append_right]; rfl
  | right i =>
    rw [Fin.append_right]
    fin_cases i <;> rfl

theorem salts_unchanged (n : Nat) (room : maskBits c h (k+l) s ≤ m)
    (x : VectorBits m) (r : Masks c h (k+l) s) :
    (Circuit.random n c h k l s (tape ((masks room).put x r))).salt =
      (Circuit.random n c h k l s (tape x)).salt := by
  funext j i
  unfold Circuit.random
  dsimp only
  apply congrArg List.ofFn
  funext t
  exact unchanged_after _ _ _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..))

end Uxn.ZK.Proof.Universal.Privacy

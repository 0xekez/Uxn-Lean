import ZKVM.Proof.Universal.Privacy.Tape

/-!
Each leaf in the three hidden trees uses its own independent salt. These
coordinates are disjoint from all mask banks and from every other leaf.
-/
namespace Uxn.ZK.Proof.Universal.Privacy
open Geometry Proximity Uniform
open Uxn.ZK.Proof.Additive.Entropy (digit digit_lt digit_inj)

abbrev Leaf (h : Nat) := Fin 3 × Point h

variable {n c h k l s m : Nat}

def offset (i : Leaf h) := i.1.val * 2^(h+4) + Circuit.rowIndex i.2

theorem offset_lt (i : Leaf h) : offset i < 3 * 2^(h+4) :=
  digit_lt i.1.isLt ⟨Circuit.rowIndex i.2,Circuit.rowIndex_lt i.2⟩

theorem offset_inj : Function.Injective (@offset h) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ eq
  let idx (r : Point h) : Fin (2^(h+4)) := ⟨Circuit.rowIndex r,Circuit.rowIndex_lt r⟩
  have digits : digit a.val _ (idx i) = digit b.val _ (idx j) := eq
  obtain ⟨same,rows⟩ := digit_inj digits
  obtain rfl := Fin.ext same
  obtain rfl : i = j := Circuit.rowIndex_inj (congrArg Fin.val rows)
  rfl

def saltBit (n c h k s : Nat) (i : Leaf h) (p : Fin (3*n)) :=
  maskBits c h k s + offset i * (3*n) + p.val

theorem saltBit_inj {i j : Leaf h} {p q : Fin (3*n)}
    (eq : saltBit n c h k s i p = saltBit n c h k s j q) : i = j ∧ p = q := by
  rw [saltBit,saltBit,Nat.add_assoc,Nat.add_assoc] at eq
  have digits : digit (offset i) _ p = digit (offset j) _ q := Nat.add_left_cancel eq
  exact ⟨offset_inj (digit_inj digits).1,(digit_inj digits).2⟩

theorem saltBit_lt (i : Leaf h) (p : Fin (3*n)) :
    saltBit n c h (k+l) s i p < Circuit.tapeLength n c h k l s := by
  rw [saltBit,Nat.add_assoc]
  exact Nat.add_lt_add_left (digit_lt (offset_lt i) p) _

variable (cap : Circuit.tapeLength n c h k l s ≤ m)

noncomputable def salt (i : Leaf h) : Lens (VectorBits m) (VectorBits (3*n)) :=
  coordinates (saltBit n c h (k+l) s i) (fun _ _ eq => (saltBit_inj eq).2)
    (fun p => (saltBit_lt i p).trans_le cap)

theorem salt_get (x : VectorBits m) (i : Leaf h) :
    List.ofFn ((salt cap i).get x) = (Circuit.random n c h k l s (tape x)).salt i.1 i.2 := rfl

theorem salt_others (i j : Leaf h) (ne : i ≠ j) (x : VectorBits m) (v : VectorBits (3*n)) :
    (salt cap j).get ((salt cap i).put x v) = (salt cap j).get x := by
  funext p
  exact unchanged _ _ (fun q => (saltBit_lt i q).trans_le cap) x v
    (j := saltBit n c h (k+l) s j p) fun _ eq => ne (saltBit_inj eq).1

theorem salt_masks (room : maskBits c h (k+l) s ≤ m) (i : Leaf h)
    (x : VectorBits m) (v : VectorBits (3*n)) :
    (masks room).get ((salt cap i).put x v) = (masks room).get x := by
  apply congrArg ((codec c h (k+l) s).trans blocks.symm)
  funext j
  refine unchanged _ _ (fun q => (saltBit_lt i q).trans_le cap) x v (j := address j) ?_
  exact fun p => Nat.ne_of_gt ((address_lt j).trans_le
    ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))

theorem salt_keep (i : Leaf h) (x : VectorBits m) (v : VectorBits (3*n)) :
    (coins (Circuit.random n c h k l s (tape ((salt cap i).put x v)))).1 =
    (coins (Circuit.random n c h k l s (tape x))).1 := by
  have room : maskBits c h (k+l) s ≤ m := (Nat.le_add_right ..).trans cap
  rw [← masks_read n room,← masks_read n room]
  exact salt_masks cap room i x v

end Uxn.ZK.Proof.Universal.Privacy

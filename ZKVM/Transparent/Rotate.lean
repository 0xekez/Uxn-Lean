import ZKVM.Transparent.Fresh

/-! Take the last L unused oracle bits to the front and exchange
them with the first L private bits. The displaced private input is
now a string of independent oracle answers. The seed is taken from
the unused tail and is independent of the comparison transcript. -/
namespace Uxn.ZK.Transparent.Expanded
open Proof.Proximity (VectorBits)
open Proof.Uniform (Lens tape interval outside Tapes)

noncomputable section
variable {z l v n : Nat}

private def rotate (z l : Nat) : Equiv.Perm (VectorBits (z+l)) :=
  Equiv.arrowCongr ((finCongr (Nat.add_comm z l)).trans finAddFlip).symm (Equiv.refl Bool)

theorem front (x : VectorBits (z+l)) {i : Nat} (h : i < l) :
    tape (rotate z l x) i = tape x (z+i) := by
  simp only [tape,dif_pos (show i < z+l by omega),dif_pos (show z+i < z+l by omega)]
  change x (finAddFlip (Fin.castAdd z (⟨i,h⟩ : Fin l))) = _
  rw [finAddFlip_apply_castAdd]
  rfl

theorem back (x : VectorBits (z+l)) {i : Nat} (h : i < z) :
    tape (rotate z l x) (l+i) = tape x i := by
  simp only [tape,dif_pos (show l+i < z+l by omega),dif_pos (show i < z+l by omega)]
  change x (finAddFlip (Fin.natAdd l (⟨i,h⟩ : Fin z))) = _
  rw [finAddFlip_apply_natAdd]
  rfl

def swap (z : Nat) (fit : l ≤ v) : Equiv.Perm (Tapes (z+l) v) :=
  ((interval z l le_rfl).exchange (interval 0 l (by omega))).trans
    (Equiv.prodCongr (rotate z l) (Equiv.refl _))

variable (fit : l ≤ v) (x : Tapes (z+l) v)

theorem first {i : Nat} (hi : i < l) :
    tape (swap z fit x).1 i = tape x.2 i := by
  rw [swap,Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map,front _ hi]
  have e := congrFun ((interval z l (le_refl (z+l))).get_put x.1
    ((interval 0 l (by omega)).get x.2)) ⟨i,hi⟩
  change _ = tape x.2 (0+i) at e
  rw [Nat.zero_add i] at e
  exact e

theorem rest {i : Nat} (hi : i < z) :
    tape (swap z fit x).1 (l+i) = tape x.1 i := by
  rw [swap,Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map,back _ hi]
  exact outside (a := z) (d := l) le_rfl (.inl hi) x.1 _

def hidden (z : Nat) (room : 3*n ≤ l) : Lens (Tapes (z+l) v) (VectorBits (3*n)) :=
  (interval z (3*n) (by omega)).first _

theorem seed_at (room : 3*n ≤ l) :
    secret n (tape (swap z fit x).2) = List.ofFn ((hidden z room).get x) := by
  apply congrArg List.ofFn
  funext i
  have e := congrFun ((interval 0 l (show 0+l ≤ v by omega)).get_put x.2
    ((interval z l le_rfl).get x.1)) ⟨i.val,i.isLt.trans_le room⟩
  change tape _ (0+i.val) = _ at e
  rw [Nat.zero_add i.val] at e
  exact e

theorem hidden_before (room : 3*n ≤ l) (s : VectorBits (3*n)) {i : Nat} (hi : i < z) :
    tape ((hidden z room).put x s).1 i = tape x.1 i :=
  outside (a := z) (d := 3*n) (by omega) (.inl hi) x.1 s

end
end Uxn.ZK.Transparent.Expanded

import ZKVM.Proof.Universal.Privacy.Mix
import ZKVM.Proof.Universal.Prover

/-!
Split the prover randomness into masks and salts. Identify the base and
auxiliary columns in the combined matrix with their two committed boards.
-/
namespace Uxn.ZK.Proof.Universal.Privacy
open Geometry Proximity
open scoped Classical

variable {n c h k l s : Nat}

def coins : Circuit.Randomness c h k l s ≃
    Masks c h (k+l) s × (Fin 3 → Point h → Bits) where
  toFun r := ((((Fin.appendEquiv k l) (r.base,r.aux),r.quotient),(r.left,r.right)),r.salt)
  invFun z :=
    let r := (Fin.appendEquiv k l).symm z.1.1.1
    ⟨r.1,r.2,z.1.1.2,z.1.2.1,z.1.2.2,z.2⟩
  left_inv r := by simp only [Equiv.symm_apply_apply]
  right_inv r := by simp only [Prod.mk.eta,Equiv.apply_symm_apply]

noncomputable def sampled (q : FriSupport.Queries n 0 (h+1)) :=
  Finset.univ.image q

theorem sampled_card (q : FriSupport.Queries n 0 (h+1)) :
    (sampled q).card ≤ 4*n := Finset.card_image_le.trans_eq (by simp)

theorem sample_hit (q : FriSupport.Queries n 0 (h+1)) (i : Fin (4*n)) : q i ∈ sampled q :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

variable (v : Circuit n c h k l s) (alpha z : Scalar c h) (d : Bits)

def actual (t : Circuit.Witness c h k l) (r : Circuit.Randomness c h k l s) :
    View c h (k+l) s :=
  let x := prepare t.before r.base
  let y := prepare (t.after alpha) r.aux
  let all := materialize (v.gates alpha) z (together x y) r.quotient
  let b := Circuit.blindWord r
  ⟨all,b,Circuit.compressed all b d⟩

def simulated (r : Circuit.Randomness c h k l s) : View c h (k+l) s :=
  simulate (v.gates alpha) z (weight (FieldAt c h) d) (coins r).1

theorem actual_eq (t : Circuit.Witness c h k l) (r : Circuit.Randomness c h k l s) :
    actual v alpha z d t r =
    honest (v.gates alpha) z (weight (FieldAt c h) d)
      (Fin.append t.before (t.after alpha)) (coins r).1 := by
  simp only [actual,together_eq,materialize_eq]
  rfl

def base (k l : Nat) (x : View c h (k+l) s) : Circuit.Board c h k :=
  fun j => x.columns (.inl (Fin.castAdd l j))

def aux (k l : Nat) (x : View c h (k+l) s) : Circuit.Board c h l :=
  fun j => x.columns (.inl (Fin.natAdd k j))

variable (t : Circuit.Witness c h k l) (r : Circuit.Randomness c h k l s)

theorem actual_base : base k l (actual v alpha z d t r) =
    Uxn.ZK.Proof.Additive.board (prepare t.before r.base) := by
  funext j
  simp only [base,actual,materialize_original,Fin.append_left]

theorem actual_aux : aux k l (actual v alpha z d t r) =
    Uxn.ZK.Proof.Additive.board (prepare (t.after alpha) r.aux) := by
  funext j
  simp only [aux,actual,materialize_original,Fin.append_right]

end Uxn.ZK.Proof.Universal.Privacy

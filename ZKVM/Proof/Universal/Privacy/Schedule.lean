import ZKVM.Proof.Universal.Privacy.Tape

/-!
A query schedule may depend on the full scalar word. The blinder is
translated first, then the rows and quotient are translated according
to the resulting schedule. The inverse recovers the rows first, so
there is no dependence on an unobserved witness in the simulator.
-/
namespace Uxn.ZK.Proof.Universal.Privacy
open Geometry Proximity Uniform
open private combine from ZKVM.Proof.View.Couple

abbrev Schedule (n c h : Nat) := (Point h → Scalar c h) → FriSupport.Queries n 0 (h+1)

variable {n c h k l s m : Nat} {slots : Fin s → Row h}

theorem schedule_mask (g : Air (grid c slots) (Fin k))
    (z : Scalar c h) (w : Weights c h k s) (schedule : Schedule n c h)
    (room : 4*n*(s+1) ≤ 2^h) {t : Secret c h k} (valid : g.Valid t) :
    ∃ e : Equiv.Perm (Masks c h k s), ∀ r,
      Same slots (sampled (schedule (honest g z w t r).top))
        (simulate g z w (e r)) (honest g z w t r) := by
  choose move top using fun r : RowMasks c h k s =>
    absorb (realRows g z t r) (Geometry.complete g valid z r.1 r.2).1 w
  choose e eq using fun b : Blind c h => rows_match g
    ((Nat.mul_le_mul_right (s+1) (sampled_card (schedule (blind b)))).trans room) z valid
  refine ⟨combine move e,?_⟩
  rintro ⟨r,b⟩
  have support : (honest g z w t (r,b)).top = blind (move r b) := (top r b).symm
  rw [support]
  refine ⟨eq (move r b) r,?_,top r b⟩
  intro i hit
  change blind (move r b) i - ∑ j, w j * simulateRows g z (e (move r b) r) j i = blind b i
  simp only [fun j => (eq (move r b) r).1 j i hit]
  rw [top,Interleave.mix,add_sub_cancel_right]

variable (v : Circuit n c h k l s) (alpha z : Scalar c h) (d : Bits)
    (schedule : Schedule n c h) {t : Circuit.Witness c h k l}

theorem scheduled (room : 4*n*(s+1) ≤ 2^h) (ok : v.Honest t)
    (cap : maskBits c h (k+l) s ≤ m) :
    ∃ e : Equiv.Perm (VectorBits m), ∀ x,
      (∀ j, maskBits c h (k+l) s ≤ j → tape (e x) j = tape x j) ∧
      let r := Circuit.random n c h k l s (tape x)
      let r' := Circuit.random n c h k l s (tape (e x))
      let q := schedule (actual v alpha z d t r).top
      r'.salt = r.salt ∧
      Same v.slots (sampled q) (simulated v alpha z d r') (actual v alpha z d t r) := by
  obtain ⟨π,hπ⟩ := schedule_mask _ z (weight (FieldAt c h) d) schedule room (ok alpha)
  let e := (masks cap).permute (fun _ => π) (fun _ _ => rfl)
  refine ⟨e,fun x => ⟨fun j hj => unchanged_after cap x _ hj,salts_unchanged n cap x _,?_⟩⟩
  have same : (masks cap).get (e x) = π ((masks cap).get x) := (masks cap).get_put x _
  rw [masks_read n cap (e x),masks_read n cap x] at same
  rw [simulated,actual_eq,same]
  exact hπ _

end Uxn.ZK.Proof.Universal.Privacy

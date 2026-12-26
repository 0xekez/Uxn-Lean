import ZKVM.Proof.Universal.Encode

/-! Indexing of the committed matrix. Base and auxiliary columns are
separated by the memory challenge. The final layer contains two quotient
pieces per translation and a free blinding polynomial. -/
namespace Uxn.ZK.Proof.Universal
open Proximity Geometry

def indexKey (k s : Nat) : Key k s ≃ Fin (k + s*2) :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.prodCongr (Equiv.refl _) finTwoEquiv.symm).trans
    finProdFinEquiv)).trans finSumFinEquiv

def weight {k s : Nat} (f : Binary) (d : Bits) : Key k s → f.K :=
  Interleave.weights f (k+s*2) d ∘ indexKey k s

namespace Interleave
variable {A I K J : Type} [Field K] [Fintype I] [Fintype A] [Fintype J]
    {C : Space I K} {r : Nat}

omit [Fintype I] in
theorem reindex (e : A ≃ J) (mask : I → K) (col : J → I → K) (w : A → K) :
    mix mask (col ∘ e) w = mix mask col (w ∘ e.symm) := by
  funext i
  unfold mix
  congr 1
  exact Finset.sum_equiv e (by simp) (by simp)

theorem safe_reindex (e : A ≃ J) {mask : I → K} {col : J → I → K} {w : A → K}
    (safe : Safe C r mask (col ∘ e) w) : Safe C r mask col (w ∘ e.symm) := by
  intro j
  rw [← reindex]
  simpa only [Function.comp_apply,Equiv.apply_symm_apply] using safe (e.symm j)

end Interleave

namespace Geometry
variable {c k s h n : Nat}

def mixExtra (n c h k s : Nat) := Interleave.extra (FieldAt c h) n (k+s*2)

def MixFits (n c h k s : Nat) :=
  3*n ≤ (FieldAt c h).width*(k+s*2) ∧
  (k+s*2) * (Fintype.card (Point h)+1) * 2^n ≤ 2^(FieldAt c h).width

theorem weight_replies (slots : Fin s → Row h)
    (mask : Point h → Scalar c h) (col : Mat (Key k s) (Point h) (Scalar c h))
    (fits : MixFits n c h k s) :
    ∃ bad : List Bits, bad.length ≤ 2^(2*n+mixExtra n c h k s) ∧
      ∀ d : Bits, d.length = n + (2*n + mixExtra n c h k s) → d ∉ bad →
        Interleave.Safe (grid c slots).code (4 * Fintype.card (Row h)) mask col
          (weight (FieldAt c h) d) := by
  obtain ⟨bad,small,ok⟩ := Interleave.replies (FieldAt c h) (grid c slots).dist
    mask (col ∘ (indexKey k s).symm) fits.1 fits.2
  refine ⟨bad,small,fun d len out => ?_⟩
  exact Interleave.safe_reindex (indexKey k s).symm
    (ok d (len.trans (Interleave.width _ fits.1)) out)

end Geometry
end Uxn.ZK.Proof.Universal

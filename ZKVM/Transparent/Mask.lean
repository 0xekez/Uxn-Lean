import ZKVM.Transparent.Entropy

/-! The masking column is interpolated on the unshifted public coset.
For that one coset the prover can request the exact mask interval,
skipping the witness, both forward transforms and the inverse. -/
namespace Uxn.ZK.Transparent.Mask
open Proof.Universal Proof.Universal.Geometry Proof.Universal.Transform
open Proof.Additive (Table label no_label extension sepA)
open Proof.Segmented.Plan (base)
open private Proof.Segmented.Windows.column from ZKVM.Proof.Segmented.Windows
open private Proof.Segmented.Rows.vector_get from ZKVM.Proof.Segmented.Rows
open private Expanded.scalar from ZKVM.Transparent.Entropy

variable {c h k : Nat}

theorem unshifted (a b : Cells c h) :
    Proof.Segmented.Windows.column (base c h)
      (wordForward (base c h).left a,wordForward (base c h).right b) 0 = b := by
  let l : Proof.Additive.Label := fun _ => false
  have transformed :
      (normalizedFreeze (base c h) a b).get l = b := by
    rw [base,Proof.Segmented.Plan.make_eq,normalized_freeze,freeze_eq,Table.get_build]
    have zero : label c 0 (h+1) l = 0 := no_label ..
    rw [zero]
    obtain ⟨q,ok,all⟩ := extension a b (sepA c 0 (h+1))
    apply Transform.ext
    intro i
    exact (all 0 i).trans (ok.2.2 i).symm
  simp only [normalizedFreeze,Table.get_build] at transformed
  simp only [Proof.Segmented.Windows.column,wordForward_eq,wordInverse_eq,Streaming.target,
    if_true]
  exact transformed

variable (d : Nat) (t : Bits) (c h k : Nat)

/-- One expansion context per column and band. All offsets refer to
the unmodified scheduled coins, regardless of the evaluation order. -/
def read : Panels.Reader c h k := fun j a _ _ =>
  let start := j.val*2^h
  let ctx := Expanded.page d t start
  Vector.ofFn fun i => Expanded.scalar d t c h ctx (start+(a+i.val))

theorem read_eq :
    read d t c h k = Panels.fromCells (fun j : Fin k => Expanded.column d t c h j.val) := by
  funext j a len le
  apply Vector.ext
  intro i hi
  simp only [read,Panels.fromCells,Vector.getElem_ofFn]
  erw [Proof.Segmented.Rows.vector_get _ (⟨a+i,by omega⟩ : Fin (2^h))]
  unfold Expanded.column
  erw [Coset.fill_get (d := h)]

end Uxn.ZK.Transparent.Mask

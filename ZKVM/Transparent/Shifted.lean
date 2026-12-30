import ZKVM.Transparent.Subcube

/-! Connect the pruned transform to a contiguous band of exact UXN rows. -/
namespace Uxn.ZK.Transparent.Shifted
open Proof.Universal Proof.Universal.Transform Proof.Universal.Geometry
open Proof.Universal.Circuit (PrivateRows materializeColumn)
open Proof.Segmented (Columns)
open private Proof.Segmented.Windows.column from ZKVM.Proof.Segmented.Windows
open private Proof.Segmented.Rows.vector_get from ZKVM.Proof.Segmented.Rows

variable {c h k : Nat} (p : Streaming.Setup c h) (t : PrivateRows c h k)
  (m : Fin k → Cells c h) (z : Scalar c h)

def dense : Columns c h k :=
  ⟨fun j => (wordForward p.left (materializeColumn (t j)),wordForward p.right (m j))⟩

def read : Panels.Reader c h k := fun j a len _ =>
  Subcube.band ((Proof.Proximity.required c 0 (h+1+1)-1).log2+1) p
    (Streaming.target z) (materializeColumn (t j)) (m j) a len

theorem read_eq : read p t m z = Panels.view p (dense p t m).get z := by
  funext j a len le
  apply Vector.ext
  intro i hi
  simp only [read,Panels.view,Panels.fromCells,Vector.getElem_ofFn,dense]
  erw [Subcube.band_eq _ _ _ _ _ a len ⟨i,hi⟩,
    Proof.Segmented.Rows.vector_get _ (⟨a+i,by omega⟩ : Fin (2^h))]
  simp only [Proof.Segmented.Windows.column,normalizedFreeze,Proof.Additive.Table.get_build,
    wordForward_eq,wordInverse_eq]
  rfl

end Uxn.ZK.Transparent.Shifted

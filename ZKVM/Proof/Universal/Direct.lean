import ZKVM.Proof.Universal.Coset
import ZKVM.Proof.Universal.WordDraw

/-! Address the mask tape in the numeric order of the row table.
No coordinate function or list of bits is needed for a private draw. -/
namespace Uxn.ZK.Proof.Universal.Circuit
open Geometry Proximity Uxn.ZK.Proof.Additive

private def maskCells (c h : Nat) (r : Coins) (j : Nat) : Cells c h :=
  let f := FieldAt c h
  let start := j*2^h
  Coset.fill (d := h) fun i => wordDraw c h r ((start+i.val)*f.width)

private theorem maskCells_eq (c h : Nat) (r : Coins) (j : Nat) :
    maskCells c h r j = sample c h r j := by
  apply Transform.ext
  intro x
  obtain ⟨i,rfl⟩ := (Adjacent.order h).surjective x
  change (maskCells c h r j).get (Coset.addr h i) = (sample c h r j).get (Adjacent.row h i)
  erw [maskCells,Coset.fill_get (d := h),sample,Table.get_build]
  have eq : rowIndex (Adjacent.row h i) = i.val := congrArg Fin.val (Adjacent.index_row i)
  rw [wordDraw_eq,eq]
  rfl

def materializeColumn {c h : Nat} (v : Row h → Scalar c h) : Cells c h :=
  Coset.fill (d := h) fun i => v (Adjacent.row h i)

theorem column_eq {c h : Nat} (v : Row h → Scalar c h) :
    materializeColumn v = Table.build v := by
  apply Transform.ext
  intro x
  obtain ⟨i,rfl⟩ := (Adjacent.order h).surjective x
  change (materializeColumn v).get (Coset.addr h i) = _
  erw [materializeColumn,Coset.fill_get (d := h),Table.get_build]
  rfl

end Uxn.ZK.Proof.Universal.Circuit

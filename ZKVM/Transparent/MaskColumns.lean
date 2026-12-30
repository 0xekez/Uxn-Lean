import ZKVM.Transparent.NativeMask

/-! The masking member of a coefficient pair is generated, interpolated
and consumed as native words. It never needs to be materialized twice
as a tree of big integers on the way into the base commitment. -/
namespace Uxn.ZK.Transparent.MaskColumns
open Proof.Universal Proof.Universal.Transform Proof.Universal.Geometry
open Proof.Segmented (Columns)
open Proof.Additive (Label Table)
open Prune (Field)
open private Tiles.parallel from ZKVM.Transparent.Tiles
open private NativeTiles.prepare NativeTiles.absorb NativeTiles.execute NativeTiles.engine
  from ZKVM.Transparent.NativeTiles
open private NativeMask.identity NativeMask.project NativeMask.read_write from ZKVM.Transparent.NativeMask
open private WideColumn.Column WideColumn.read WideColumn.write WideColumn.forward
  WideColumn.forward_eq from ZKVM.Proof.Universal.Wide.Transform

variable {h m : Nat} (active : Label → Bool) (old : Tiles.Buffers h)
  (t : Nat) (p : Mix (Field t) h)
  (x : Fin m → Tree (Field t) h) (y : Fin m → WideColumn.Column h)

private def coefficients : Fin m → Tree (Field t) h × Tree (Field t) h :=
  fun j => (x j, normalizedForward p.right (NativeMask.project t (y j)))

private def execute : Tiles.Buffers h :=
  if ht : t = 9 then by
    subst t
    exact NativeTiles.absorb p active old
      (Tiles.parallel fun j => (WideColumn.read (x j),WideColumn.forward p.right (y j)))
  else NativeTiles.engine active old t p (coefficients t p x y)

private theorem execute_eq :
    execute active old t p x y = NativeTiles.engine active old t p (coefficients t p x y) := by
  unfold execute
  split
  · subst t
    simp only [NativeTiles.engine,dif_pos rfl,NativeTiles.execute,NativeTiles.prepare,coefficients,
      NativeMask.identity,← WideColumn.forward_eq,NativeMask.read_write]
  · rfl

variable {c k : Nat} (s : Streaming.Setup c h) (u : Columns c h k)
  (left : Fin k → Cells c h) (d : Nat) (key : Bits) (js : List (Fin k)) (prior : Tiles.Buffers h)

/-- Other passes still consume field trees. Keep the mask in native
lanes at least through interpolation, then convert the result once. -/
private def transform (i : Nat) (r : Plan (Field i) h) (v : WideColumn.Column h) : Tree (Field i) h :=
  if ht : i = 9 then by subst i; exact WideColumn.write (WideColumn.forward r v)
  else normalizedForward r (NativeMask.project i v)

private theorem transform_eq (r : Plan (Field t) h) (v : WideColumn.Column h) :
    transform t r v = normalizedForward r (NativeMask.project t v) := by
  unfold transform
  split
  · subst t
    rw [NativeMask.identity]
    exact WideColumn.forward_eq ..
  · rfl

private theorem mask (j : Nat) (w : (FieldAt c h).width = 512) :
    NativeMask.project ((Proof.Proximity.required c 0 (h+1+1)-1).log2+1)
      (Draw.column d key j h) = Expanded.column d key c h j := by
  apply Transform.ext
  intro i
  erw [NativeMask.project,Table.get_build]
  exact Draw.column_eq d key _ c h w i

def interpolate (j : Nat) : Cells c h :=
  if (FieldAt c h).width = 512 then
    transform ((Proof.Proximity.required c 0 (h+1+1)-1).log2+1) s.right (Draw.column d key j h)
  else wordForward s.right (Expanded.column d key c h j)

theorem interpolate_eq (j : Nat) :
    interpolate s d key j = wordForward s.right (Expanded.column d key c h j) := by
  unfold interpolate
  by_cases w : (FieldAt c h).width = 512
  · erw [if_pos w,transform_eq,mask d key j w,wordForward_eq]
    rfl
  · erw [if_neg w]

def update :=
  let i := (Proof.Proximity.required c 0 (h+1+1)-1).log2+1
  if i = 9 ∧ (FieldAt c h).width = 512 then
    let ids := js.toArray
    execute active prior i s (fun j : Fin js.length => left ids[j.val])
      (fun j => Draw.column d key ids[j.val].val h)
  else NativeTiles.update active s u js prior

theorem update_eq (eq : ∀ j, u.get j = (left j,wordForward s.right (Expanded.column d key c h j.val))) :
    update active s u left d key js prior = NativeTiles.update active s u js prior := by
  unfold update
  dsimp only
  split
  · next level =>
    erw [execute_eq]
    unfold NativeTiles.update
    dsimp only
    rw [if_pos ⟨level.1,by rw [level.2]⟩]
    unfold coefficients
    simp only [mask d key _ level.2,eq,wordForward_eq]
    rfl
  · rfl

end Uxn.ZK.Transparent.MaskColumns

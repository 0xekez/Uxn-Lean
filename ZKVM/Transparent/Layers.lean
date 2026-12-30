import ZKVM.Transparent.Heap
import ZKVM.Transparent.Cube
import ZKVM.Transparent.Fibre

/-! Publish the narrow layers and cache each successive FRI fold. -/
namespace Uxn.ZK.Transparent.Compact
open Proof.Protocol
open Proof.Universal
open Proof.Seed (Blocks)
variable (H : Blocks) (n : Nat)

def send (ls : List Layer) (a : Draft) :=
  publish H n a.id (collect H (3*n) a.id a.height (leaf H (3*n) a.id ∘ a.rows))
    a.rows a.extra a.data ls

theorem send_eq (ls : List Layer) (a : Draft) :
    send H n ls a = Proof.Seed.Resident.send H n ls a := by
  simp only [send,publish,tree_eq,Proof.Seed.Resident.send]

/-- A fold is a parallel map over the next cube, followed by random access
in little-endian order. The cache is shared across every opening. -/
@[noinline] def parallelCache {α : Type} {d : Nat} (w : Proof.Proximity.VectorBits d → α) :
    Fri.Cached α d :=
  let data := Proof.Segmented.Gates.distribute 4 fun j : Fin (2^d) => w (fun i => j.val.testBit i.val)
  ⟨fun i =>
    let k := BitVec.ofBoolListLE (List.ofFn i)
    data[k.toNat]'(by simpa only [List.length_ofFn] using k.isLt)⟩

theorem parallelCache_eq {α : Type} {d : Nat} (w : Proof.Proximity.VectorBits d → α) :
    parallelCache w = Fri.cache w := by
  simp only [parallelCache,Fri.cache,Proof.Segmented.Gates.distribute_eq]

@[noinline] def scalarCache {width d : Nat}
    (w : Proof.Proximity.VectorBits d → BitVec width) : Fri.Cached (BitVec width) d :=
  if d ≤ 19 then parallelCache w else
    let data := Cube.pack fun j : Fin (2^d) => w (fun i => j.val.testBit i.val)
    ⟨fun i =>
      let k := BitVec.ofBoolListLE (List.ofFn i)
      data.get ⟨k.toNat,by simpa only [List.length_ofFn] using k.isLt⟩⟩

theorem scalarCache_eq {width d : Nat} (w : Proof.Proximity.VectorBits d → BitVec width) :
    scalarCache w = Fri.cache w := by
  unfold scalarCache
  split
  · exact parallelCache_eq w
  simp only [Cube.pack_eq,Fri.cache,Vector.getElem_ofFn]

variable (c h : Nat)
open Proof.Universal.Geometry (Scalar)

def foldLayers : ∀ j ≤ h+1, List Layer → (Fri.Point j → Scalar c h) → Proof.Proximity.Batch
  | 0, _, ls, w => ⟨send H n ls (Fri.terminalWord (Geometry.FieldAt c h) n (h+1) ls.length w),ls⟩
  | j+1, le, ls, w =>
    let a := send H n ls (Fri.draft (Geometry.FieldAt c h) n (h+1) ls.length (j+1) w)
    foldLayers j (Nat.le_of_succ_le le) (a::ls)
      (scalarCache (Fibre.reduce c h j le w (Fri.read (Geometry.FieldAt c h) a.reply)).get).get

theorem fold_eq {k l s : Nat} (v : Circuit n c h k l s)
    (j : Nat) (le : j ≤ h+1) (ls : List Layer) (w : Fri.Point j → Scalar c h) :
    foldLayers H n c h j le ls w = Proof.Seed.Resident.emit H v.plan j le ls w := by
  induction j generalizing ls with
  | zero => rw [foldLayers,Proof.Seed.Resident.emit,send_eq]
  | succ j ih =>
    rw [foldLayers,Proof.Seed.Resident.emit,send_eq]
    erw [ih,scalarCache_eq,Fibre.reduce_eq]
    rfl

theorem oldest (j : Nat) (le : j ≤ h+1) (ls : List Layer) (b : Layer) (w : Fri.Point j → Scalar c h) :
    let z := foldLayers H n c h j le (ls ++ [b]) w
    z.layers.dropLast ++ [b] = z.layers := by
  induction j generalizing ls with
  | zero => simp [foldLayers]
  | succ j ih =>
    rw [foldLayers]
    exact ih _ (_::ls) _

end Uxn.ZK.Transparent.Compact

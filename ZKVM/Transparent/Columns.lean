import ZKVM.Transparent.Linear
import ZKVM.Transparent.Crown
import ZKVM.Transparent.RowHash
import ZKVM.Transparent.Tiles

/-! Auxiliary and quotient commitments stream by coset. After the final
challenge, select just the requested coordinates in a second pass.
No dense evaluation table is kept in the prover transcript. -/
namespace Uxn.ZK.Transparent.Series
open Proof.Universal
open Proof.Universal.Geometry
open Proof.Universal.Circuit
open Proof.Segmented.Gates (distribute distribute_eq)
open Proof.Additive (Label Table select localIndex)
open Proof.Protocol (Layer)
open Proof.Proximity (Address resize)
open private Proof.Segmented.Rows.vector Proof.Segmented.Rows.vector_get from ZKVM.Proof.Segmented.Rows
open private Compact.store Compact.read Compact.read_store from ZKVM.Transparent.Tree
open private Compact.join Compact.join_eq from ZKVM.Transparent.Slices
open private Proof.Segmented.Gates.partition Proof.Segmented.Gates.partition_eq
  from ZKVM.Proof.Segmented.Rows

/-- Allow up to sixteen tasks at small heights. Each task needs its own
two transforms, so halve concurrency at each doubling beyond 2^16. -/
private def columns (h : Nat) {m : Nat} (f : Fin m → α) :=
  Proof.Segmented.Gates.partition f (min 4 (20-h)) 0 m (by omega)

private theorem columns_eq (h : Nat) {m : Nat} (f : Fin m → α) :
    columns h f = Vector.ofFn f := by
  rw [columns,Proof.Segmented.Gates.partition_eq]
  simp

variable {c h k : Nat} (n id : Nat) (x : Fin k → Label → Cells c h)
  (salt : Point h → Bits)

def matrix : Board c h k := fun j i => (x j (select i)).get (localIndex i)

def payload (i : Point h) :=
  Proof.Columns.encodeRow (FieldAt c h) (fun j => matrix x j i) (salt i)

@[noinline] private def slice (b : Label) :=
  let pack := decide (2^22 < k*2^h)
  let data := columns h fun j : Fin k =>
    Window.save (w := (FieldAt c h).width) pack (Proof.Segmented.Rows.vector (d := h) (x j b))
  distribute 4 fun i : Fin (2^h) =>
    Proof.Seed.RowHash.digest n id (c := c) (h := h)
      (Vector.ofFn fun j : Fin k => data[j.val].get i) (salt (Compact.join b (Adjacent.row h i)))

private theorem get {A : Type} {m : Nat} (f : Fin m → A) (i : Fin m) :
    (Vector.ofFn f).get i = f i := Vector.getElem_ofFn i.isLt

private theorem slice_eq (i : Point h) :
    (slice n id x salt (select i)).get (Adjacent.index (h := h) (localIndex i)) =
      Compact.leaf publicHash (3*n) id (payload x salt i) := by
  simp only [slice,columns_eq,distribute_eq,get,Vector.getElem_ofFn,
    Proof.Seed.RowHash.digest_eq,Adjacent.row_index,Compact.join_eq,payload]
  apply congrArg (fun f => Compact.leaf publicHash (3*n) id
    (Proof.Columns.encodeRow (FieldAt c h) f (salt i)))
  funext j
  erw [get,Window.load,Proof.Segmented.Rows.vector_get _ (Adjacent.index (h := h) (localIndex i))]
  simp only [Coset.addr,Adjacent.row_index,matrix]
  rfl

/-- The bottom digest of every coset lives until the other cosets
arrive. Pack those bits before moving to the next coset. -/
@[noinline] private def packed (b : Label) :=
  (slice n id x salt b).map fun a => Compact.store (Scale.expand a)

private abbrev Images (h : Nat) := Table (Vector (Nat × ByteArray) (2^h)) 4

@[noinline] private def digests (images : Images h) (i : Point h) :=
  Scale.shrink (Compact.read ((images.get (select i)).get (Adjacent.index (h := h) (localIndex i))))

private theorem digests_eq : digests (Table.build (packed n id x salt)) =
    Compact.leaf publicHash (3*n) id ∘ payload x salt := by
  funext i
  unfold digests
  have mapped {A B : Type} {m : Nat} (v : Vector A m) (f : A → B) (j : Fin m) :
      (v.map f).get j = f (v.get j) := Vector.getElem_map ..
  rw [Table.get_build,packed,mapped,Compact.read_store]
  erw [slice_eq n id x salt i]
  simp only [Function.comp_apply,Compact.leaf,Scale.expand_shrink]

def nodes : Compact.Nodes (h+4) :=
  Crown.nodes (digests (Table.build (packed n id x salt))) (payload x salt) (digests_eq n id x salt)

theorem nodes_eq : nodes n id x salt =
    Compact.collect publicHash (3*n) id (h+4) (Compact.leaf publicHash (3*n) id ∘ payload x salt) := by
  rw [nodes,Crown.nodes_eq,digests_eq]

variable (points : Array (Point h))

private def index (h : Nat) (i : Point h) := (Adjacent.index (h := h+4) i).val

/-- An opening needs one element of the sixteen-coset table. Release
the other fifteen as soon as their own openings have been selected. -/
private structure Bucket (c h k : Nat) where
  coordinates : Array (Point h)
  locations : Std.HashMap Nat (Fin coordinates.size)
  data : Vector (Vector (Scalar c h) coordinates.size) k

@[noinline] private def gather (l : Label) : Bucket c h k :=
  let a := points.filter fun i =>
    Adjacent.index (h := 4) (select i) == Adjacent.index (h := 4) l
  let m := (List.finRange a.size).foldl
    (fun m i => m.insert (index h a[i.val]) i) (∅ : Std.HashMap Nat (Fin a.size))
  ⟨a,m,columns h fun j =>
    let data := x j l
    Vector.ofFn fun i => data.get (localIndex a[i.val])⟩

private def lookup (v : Bucket c h k) (i : Point h) :=
  match v.locations[index h i]? with
  | some a =>
    if index h v.coordinates[a.val] = index h i then
      Proof.Columns.encodeRow (FieldAt c h) (fun j : Fin k => v.data[j.val][a.val]) (salt i)
    else payload x salt i
  | none => payload x salt i

private def read (images : Table (Bucket c h k) 4) (i : Point h) :=
  lookup x salt (images.get (select i)) i

private theorem cell (l : Label) (j : Fin k) (i : Fin (gather x points l).coordinates.size) :
    (gather x points l).data[j.val][i.val] =
      (x j l).get (localIndex (gather x points l).coordinates[i.val]) := by
  simp only [gather,columns_eq,Vector.getElem_ofFn]

private theorem read_eq : read x salt (Table.build (gather x points)) = payload x salt := by
  funext i
  rw [read,Table.get_build,lookup]
  split
  · rename_i a _
    split
    · rename_i e
      have eq : (gather x points (select i)).coordinates[a.val] = i :=
        (Adjacent.order (h+4)).symm.injective (Fin.ext e)
      simp only [cell,eq,payload,matrix]
    · rfl
  · rfl

variable (root : Compact.Nodes (h+4)) (extra : Nat) (ls : List Layer)

def layer : Layer :=
  let images := Table.build (gather x points)
  Compact.publish publicHash n id root (read x salt images) extra [] ls

theorem layer_eq :
    layer n id x salt points root extra ls =
      Compact.publish publicHash n id root (payload x salt) extra [] ls := by
  simp only [layer,read_eq]

theorem send_eq :
    layer n id x salt points (nodes n id x salt) extra ls =
      Compact.send publicHash n ls (draft id extra [] (matrix x) salt) := by
  rw [layer_eq,nodes_eq]
  rfl

end Uxn.ZK.Transparent.Series

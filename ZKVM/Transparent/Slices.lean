import ZKVM.Transparent.Layers
import ZKVM.Proof.Segmented.Prove

/-! Transpose one of the sixteen translates at a time. The coordinates
are interleaved in Merkle order, so the sixteenth pass completes the leaf
digests. Openings gather only the selected cells of each base column. -/
namespace Uxn.ZK.Transparent.Compact
open Proof.Protocol
open Proof.Universal
open Proof.Universal.Geometry
open Proof.Universal.Transform
open Proof.Universal.Streaming (Setup dense)
open Proof.Segmented (Columns)
open Proof.Segmented.Gates (distribute distribute_eq)
open Proof.Additive (Label select localIndex reassemble embed Table board)
open private Proof.Segmented.Rows.vector Proof.Segmented.Rows.vector_get from ZKVM.Proof.Segmented.Rows
open private Proof.Segmented.Gather.lookup Proof.Segmented.Gather.lookup_eq
  Proof.Segmented.Gather.openings from ZKVM.Proof.Segmented.Finish

variable (H : Proof.Seed.Blocks) (n : Nat)

structure Hasher where
  row : ∀ {c h k}, Vector (Scalar c h) k → Bits → ByteArray
  exactRow : ∀ {c h k} (u : Vector (Scalar c h) k) salt, row u salt =
    leaf H (3*n) 0 (Proof.Columns.encodeRow (FieldAt c h) u.get salt)

def basic : Hasher H n where
  row u salt := leaf H (3*n) 0 (Proof.Columns.encodeRow _ u.get salt)
  exactRow _ _ := rfl

variable {c h k : Nat} (p : Setup c h) (x : Columns c h k)
    (salt : Point h → Bits)

private def join (b : Label) (i : Row h) : Point h :=
  Proof.Proximity.xorBits (Proof.Proximity.Cube.extend _ i) (embed 0 (h+1) b)

private theorem join_eq (i : Point h) : join (select i) (localIndex i) = i :=
  reassemble i

@[noinline] private def columnsAt (b : Label) : Vector (Vector (Scalar c h) (2^h)) k :=
  let q := p.targets.get b
  distribute 4 fun j =>
    let u := x.get j
    Proof.Segmented.Rows.vector (d := h) (wordInverse q.2 q.1 u.1 u.2)

private theorem generated {α : Type} {k : Nat} (f : Fin k → α) (i : Fin k) :
    (Vector.ofFn f).get i = f i := Vector.getElem_ofFn i.isLt

private theorem at_point (i : Point h) :
    let data := columnsAt p x (select i)
    let t := Adjacent.index (h := h) (localIndex i)
    (Vector.ofFn (fun j : Fin k => data[j.val][t.val])).get =
      fun j => board (dense p x.unpack) j i := by
  intro data t
  funext j
  simp only [data,columnsAt,distribute_eq,generated,Vector.getElem_ofFn]
  erw [Proof.Segmented.Rows.vector_get _ t]
  simp only [Coset.addr,t,Adjacent.row_index,board,dense,
    Vector.getElem_ofFn,Columns.unpack_get,Table.get_build,Streaming.transform]
  erw [wordInverse_eq]
  rfl

variable (hash : Hasher H n)

@[noinline] def slice (b : Label) : Vector ByteArray (2^h) :=
  let data := columnsAt p x b
  distribute 4 fun i =>
    hash.row (c := c) (h := h) (Vector.ofFn fun j : Fin k => data[j.val][i.val])
      (salt (join b (Adjacent.row h i)))

def leaves : Point h → ByteArray :=
  let roots := Table.build (slice H n p x salt hash)
  fun i => (roots.get (select i)).get (Adjacent.index (h := h) (localIndex i))

def payload (i : Point h) :=
  Proof.Columns.encodeRow (FieldAt c h) (fun j => board (dense p x.unpack) j i) (salt i)

theorem leaves_eq : leaves H n p x salt hash = leaf H (3*n) 0 ∘ payload p x salt := by
  funext i
  simp only [leaves,Table.get_build,slice,distribute_eq,generated,
    Hasher.exactRow,Adjacent.row_index,join_eq,Function.comp_apply,payload]
  exact congrArg (fun w => leaf H (3*n) 0 (Proof.Columns.encodeRow (FieldAt c h) w (salt i)))
    (at_point p x i)

/-- Build the slices before passing the lookup function to the collector.
A partially applied function here would regenerate them for every leaf. -/
def nodes : Nodes (h+4) :=
  let roots := Table.build (slice H n p x salt hash)
  collect H (3*n) 0 (h+4) fun i =>
    (roots.get (select i)).get (Adjacent.index (h := h) (localIndex i))

theorem nodes_eq : nodes H n p x salt hash =
    collect H (3*n) 0 (h+4) (leaf H (3*n) 0 ∘ payload p x salt) := by
  rw [← leaves_eq H n p x salt hash]
  rfl

@[inline] def cached (xs : List (Streaming.Opening p x.unpack)) : Point h → Bits :=
  let bank := xs.foldl (fun m o => m.insert (Adjacent.index (h := h+4) o.point).val o)
    (∅ : Std.HashMap Nat (Streaming.Opening p x.unpack))
  fun i => Proof.Columns.encodeRow (FieldAt c h) (Proof.Segmented.Gather.lookup p x bank i).get (salt i)

theorem cached_eq (xs : List (Streaming.Opening p x.unpack)) :
    cached p x salt xs = payload p x salt := by
  simp only [cached,Proof.Segmented.Gather.lookup_eq]
  rfl

def base (d : Nodes (h+4)) (label : Bits) (xs : List (Streaming.Opening p x.unpack)) :=
  publish H n 0 d (cached p x salt xs) (scalarExtra n c h) label []

theorem base_eq (label : Bits) (xs : List (Streaming.Opening p x.unpack)) :
    base H n p x salt (nodes H n p x salt hash) label xs =
      Proof.Seed.Resident.send H n [] (Circuit.draft 0 (scalarExtra n c h) label
        (board (dense p x.unpack)) salt) := by
  rw [base,cached_eq,nodes_eq,publish,tree_eq]
  rfl

def restore (d : Nodes (h+4)) (label : Bits) (v : Fri.Plan (FieldAt c h) n 3 (h+1))
    (z : Proof.Proximity.Batch) : Codec.Bundle :=
  let qs := v.requests z.messages z.final.reply
  let xs := Proof.Segmented.Gather.openings p x qs z.layers.length
  let layers := z.final :: (z.layers.dropLast ++ [base H n p x salt d label xs])
  Scale.close layers (qs.filterMap (Proof.Proximity.Address.pick layers))

theorem restore_eq (label : Bits) (v : Fri.Plan (FieldAt c h) n 3 (h+1))
    (z : Proof.Proximity.Batch) (d : Nodes (h+4))
    (last : z.layers.dropLast ++ [base H n p x salt d label []] = z.layers) :
    restore H n p x salt d label v z =
      Scale.close z.all ((v.requests z.messages z.final.reply).filterMap
        (Proof.Proximity.Address.pick z.all)) := by
  simp only [restore,base,cached_eq,Proof.Proximity.Batch.all] at last ⊢
  erw [cached_eq,last]

end Uxn.ZK.Transparent.Compact

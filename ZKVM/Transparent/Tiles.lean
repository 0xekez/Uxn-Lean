import ZKVM.Transparent.Entropy

/-! Incremental hashing of column batches. One SHAKE state per row
suffices between batches. Each pair of transforms in the batch is used
by all sixteen cosets before it can be released. -/
namespace Uxn.ZK.Transparent.Tiles
open Proof.Universal
open Proof.Universal.Geometry
open Proof.Universal.Transform
open Proof.Universal.Streaming (Setup dense)
open Proof.Segmented (Columns)
open Proof.Segmented.Gates (distribute distribute_eq)
open Proof.Additive (Label select localIndex Table board)
open private Proof.Segmented.Rows.vector Proof.Segmented.Rows.vector_get from ZKVM.Proof.Segmented.Rows
open private Proof.Segmented.Gates.partition Proof.Segmented.Gates.partition_eq
  from ZKVM.Proof.Segmented.Rows
open private Proof.Seed.Packed Proof.Seed.pack Proof.Seed.batch Proof.Seed.tagged
  from ZKVM.Proof.Seed.Family
open private Proof.Seed.Octets.start Proof.Seed.Octets.absorb Proof.Seed.Octets.absorb_eq
  Proof.Seed.Octets.finish from ZKVM.Transparent.Feed
open private Compact.join Compact.join_eq from ZKVM.Transparent.Slices
open Proof.Seed

def split {α : Type} (size : Nat) (xs : List α) : List (List α) :=
  if h : xs.length ≤ size+1 then [xs]
  else xs.take (size+1) :: split size (xs.drop (size+1))
termination_by xs.length
decreasing_by simp; omega

theorem flatten {α : Type} (size : Nat) (xs : List α) : (split size xs).flatten = xs := by
  rw [split]
  split
  · simp
  · rw [List.flatten_cons,flatten,List.take_append_drop]
termination_by xs.length
decreasing_by simp; omega

private def parallel {α : Type} {k : Nat} (f : Fin k → α) :=
  Proof.Segmented.Gates.partition f 4 0 k (by omega)

private theorem parallel_eq {α : Type} {k : Nat} (f : Fin k → α) :
    parallel f = Vector.ofFn f := by
  rw [parallel,Proof.Segmented.Gates.partition_eq]
  simp

variable {c h k : Nat} (p : Setup c h) (x : Columns c h k)
  (js : List (Fin k))

abbrev Buffers (h : Nat) := Table (Vector Proof.Seed.Packed (2^h)) 4

private def entries :=
  let idx := js.toArray
  parallel fun j : Fin js.length => x.get idx[j.val]

private theorem entry (j : Fin js.length) : (entries x js)[j.val] = x.get (js.get j) := by
  simp [entries,parallel_eq]

@[noinline] private def transform (b : Label) {m : Nat} (u : Vector (Streaming.Pair c h) m) :
    Vector (Vector (Scalar c h) (2^h)) m :=
  let t := p.targets.get b
  parallel fun j =>
    Proof.Segmented.Rows.vector (d := h) (wordInverse t.2 t.1 u[j.val].1 u[j.val].2)

private def sectionAt (b : Label) (i : Fin (2^h)) :=
  let data := transform p b (entries x js)
  Vector.ofFn fun j : Fin js.length => data[j.val][i.val]

private theorem section_eq (i : Point h) :
    (sectionAt p x js (select i) (Adjacent.index (h := h) (localIndex i))).get =
      fun j => board (dense p x.unpack) (js.get j) i := by
  funext j
  simp only [sectionAt,transform,parallel_eq,Vector.getElem_ofFn,entry]
  have get {α} {m} (f : Fin m → α) (a : Fin m) : (Vector.ofFn f).get a = f a :=
    Vector.getElem_ofFn a.isLt
  erw [get,Proof.Segmented.Rows.vector_get _ (Adjacent.index (h := h) (localIndex i))]
  simp only [Coset.addr,Adjacent.row_index,board,dense,
    Vector.getElem_ofFn,Columns.unpack_get,Table.get_build,Streaming.transform]
  erw [wordInverse_eq]
  rfl

def part (i : Point h) :=
  js.flatMap fun j => (FieldAt c h).write (board (dense p x.unpack) j i)

@[noinline] def update (active : Label → Bool) (old : Buffers h) : Buffers h :=
  let u := entries x js
  Table.build fun b =>
    let prior := old.get b
    if !active b then prior else
    let data := transform p b u
    distribute 4 fun i : Fin (2^h) =>
      let v := Vector.ofFn fun j : Fin js.length => data[j.val][i.val]
      Proof.Seed.Octets.absorb prior[i.val] (Compact.words (c := c) (h := h) v ((FieldAt c h).width/64))

def state (a : Buffers h) (i : Point h) :=
  (a.get (select i))[(Adjacent.index (h := h) (localIndex i)).val]

theorem update_eq (ok : 64*((FieldAt c h).width/64) = (FieldAt c h).width)
    (active : Label → Bool) (old : Buffers h) (i : Point h) (hit : active (select i)) :
    state (update p x js active old) i = (part p x js i).foldl Proof.Seed.pack (state old i) := by
  have words := Compact.words_eq (c := c) (h := h)
    (sectionAt p x js (select i) (Adjacent.index (h := h) (localIndex i))) _ ok
  rw [section_eq,Proof.Columns.block] at words
  have flat : (List.finRange js.length).flatMap (fun j =>
      (FieldAt c h).write (board (dense p x.unpack) (js.get j) i)) = part p x js i := by
    rw [part]
    conv => rhs; arg 2; rw [← List.map_get_finRange js]
    rw [List.flatMap_map]
  rw [flat] at words
  simp only [state,update,Table.get_build,hit,Bool.not_true,Bool.false_eq_true,if_false,
    distribute_eq,Vector.getElem_ofFn,
    Proof.Seed.Octets.absorb_eq,← words,sectionAt]

end Uxn.ZK.Transparent.Tiles

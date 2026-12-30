import ZKVM.Transparent.Prune
import ZKVM.Transparent.RowBytes

/-! All requested coordinates share one compiled plan per translate.
A worker unpacks one coefficient pair, evaluates the small projections,
and keeps only the requested field elements. -/
namespace Uxn.ZK.Transparent.Prune
open Proof.Universal
open Proof.Universal.Geometry
open Proof.Universal.Streaming (Setup Opening dense)
open Proof.Segmented (Columns)
open Proof.Segmented.Gates (distribute distribute_eq)
open Proof.Additive (Table Label select localIndex board)
open Proof.Proximity (Address resize Batch)

variable {c h k : Nat} (p : Setup c h) (x : Columns c h k) (points : List (Point h))

private def group (l : Label) : Array (Point h) :=
  (points.filter fun v => Adjacent.index (h := 4) (select v) == Adjacent.index (h := 4) l).toArray

private theorem selected (l : Label) (i : Fin (group points l).size) :
    select (group points l)[i.val] = l := by
  let pred := fun v : Point h => Adjacent.index (h := 4) (select v) == Adjacent.index (h := 4) l
  have lt : i.val < (points.filter pred).length := by simpa only [group,List.size_toArray] using i.isLt
  have hit := (List.mem_filter.mp (List.getElem_mem lt)).2
  unfold group at *
  rw [List.getElem_toArray]
  exact (Adjacent.order 4).symm.injective (eq_of_beq hit)

private def locals : Groups h := fun l => (group points l).map localIndex

@[noinline] private def evaluate
    (f : Cells c h → Cells c h → Table (Array (Scalar c h)) 4) :=
  distribute 3 fun j =>
    let u := x.get j
    f u.1 u.2

private def results : Vector (Table (Array (Scalar c h)) 4) k :=
  evaluate x (compile ((Proof.Proximity.required c 0 (h+1+1)-1).log2+1) p (locals points)).run

private def cell (data : Vector (Table (Array (Scalar c h)) 4) k) (l : Label) (i : Nat) (j : Fin k) :=
  ((data[j.val].get l)[i]?).getD (0 : Scalar c h)

private theorem cell_eq (l : Label) (i : Fin (group points l).size) (j : Fin k) :
    cell (results p x points) l i.val j =
      board (dense p x.unpack) j (group points l)[i.val] := by
  let kernel := compile ((Proof.Proximity.required c 0 (h+1+1)-1).log2+1) p (locals points)
  have eq := kernel.correct (x.get j).1 (x.get j).2 l ⟨i.val,by
    unfold locals
    erw [Array.size_map]
    exact i.isLt⟩
  unfold locals at eq
  erw [Array.getElem_map] at eq
  unfold cell results evaluate
  erw [distribute_eq,Vector.getElem_ofFn]
  simp only [Vector.getElem_ofFn,board,dense,
    Table.get_build,Streaming.transform,Columns.unpack_get,selected]
  erw [eq]
  rfl

private def openings : List (Opening p x.unpack) :=
  let data := results p x points
  (List.finRange (2^4)).flatMap fun label =>
    let l := Adjacent.row 4 label
    let a := group points l
    List.ofFn fun i : Fin a.size =>
      ⟨a[i.val],Vector.ofFn (cell data l i.val),by
        intro j
        rw [Vector.getElem_ofFn]
        exact cell_eq p x points l i j⟩

private def wanted (qs : List Address) (pos : Nat) : List (Point h) :=
  qs.filterMap fun a => if a.position = pos then some (resize (h+4) a.index) else none

variable (n : Nat) (salt : Point h → Bits) (d : Compact.Nodes (h+4)) (label : Bits)
  (v : Fri.Plan (FieldAt c h) n 3 (h+1)) (z : Batch)

def restore :=
  let qs := v.requests z.messages z.final.reply
  let xs := openings p x (wanted qs z.layers.length)
  let layers := z.final :: (z.layers.dropLast ++ [RowBytes.base n p x salt d label xs])
  Scale.close layers (qs.filterMap (Address.pick layers))

theorem restore_eq :
    restore p x n salt d label v z = Compact.restore publicHash n p x salt d label v z := by
  let f := fun b : Proof.Protocol.Layer =>
    let layers := z.final :: (z.layers.dropLast ++ [b])
    Scale.close layers ((v.requests z.messages z.final.reply).filterMap (Address.pick layers))
  have same (xs ys : List (Opening p x.unpack)) :
      Compact.base publicHash n p x salt d label xs = Compact.base publicHash n p x salt d label ys := by
    unfold Compact.base
    rw [Compact.cached_eq p x salt xs,Compact.cached_eq p x salt ys]
  exact congrArg f ((RowBytes.base_eq ..).trans (same _ _))

end Uxn.ZK.Transparent.Prune

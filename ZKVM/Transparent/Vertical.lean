import ZKVM.Transparent.RowRoots
import ZKVM.Transparent.Reopen

/-! Release an auxiliary or quotient coset after merging its digests
with the preceding subtree. Reopen all sixteen labels for the selected
local rows to serve the bottom four steps of each authentication path. -/
namespace Uxn.ZK.Transparent.Vertical
open Proof.Universal Proof.Universal.Geometry
open Proof.Protocol (Layer)
open Proof.Additive (Label select localIndex Table)
open Proof.RO.Merkle (Index)
open Series (payload)
open private Series.slice Series.slice_eq Series.gather Series.Bucket Series.Bucket.coordinates Series.Bucket.locations
  Series.Bucket.data Series.index
  Series.cell Series.read Series.read_eq from ZKVM.Transparent.Columns
open private Series.points from ZKVM.Transparent.Reopen

variable {c h k : Nat}

theorem label_eq (i : Index h) (l : Label) :
    select (b := 0) (h := h+1) (Fin.append (m := h) (n := 4) i l) = l := by
  funext j
  rw [select,dif_pos (show Proof.Constraint.dim 0 (h+1) + j.val < h+1+(0+3) by
    unfold Proof.Constraint.dim; omega)]
  exact Fin.append_right i l j

theorem row_eq (i : Index h) (l : Label) :
    localIndex (b := 0) (h := h+1) (Fin.append (m := h) (n := 4) i l) = i :=
  funext (Fin.append_left i l)

def use (n h : Nat) := n ≤ 512 ∧ n%8 = 0 ∧ 18 ≤ h

instance (n h : Nat) : Decidable (use n h) := by unfold use; infer_instance

variable (n id : Nat) (x : Fin k → Label → Cells c h) (salt : Point h → Bits)

private theorem cellHash (l : Label) (i : Index h) :
    (Series.slice n id x salt l).get (Adjacent.index (h := h) i) =
      Compact.leaf publicHash (3*n) id (payload x salt (Fin.append (m := h) (n := 4) i l)) := by
  have eq := Series.slice_eq n id x salt (Fin.append (m := h) (n := 4) i l)
  rw [label_eq,row_eq] at eq
  exact eq

@[noinline] private def leaves (align : 3*n%8 = 0) (l : Label) : Spine.Row (3*n) h :=
  let v := Series.slice n id x salt l
  Spine.make align (fun i => payload x salt (Fin.append (m := h) (n := 4) i l)) v.get (cellHash n id x salt l)

private theorem leaves_eq (align : 3*n%8 = 0) :
    Spine.Correct (Compact.leaf publicHash (3*n) id ∘ payload x salt)
      (leaves n id x salt align) :=
  fun l i => Spine.make_eq align _ _ (cellHash n id x salt l) i

def retain : Spine.Store h :=
  if yes : use (3*n) h then
    let p := Branch.plan (3*n) id yes.1 yes.2.1
    Spine.upper p (Spine.reduce p (d := 4) (leaves n id x salt yes.2.1))
  else .full (Series.nodes n id x salt)

theorem retain_eq :
    Spine.Store.use (3*n) id (retain n id x salt)
      (Compact.leaf publicHash (3*n) id ∘ payload x salt) = Series.nodes n id x salt := by
  rw [retain]
  split
  · rw [Series.nodes_eq]
    apply Spine.upper_eq
    apply Spine.reduced
    exact leaves_eq n id x salt _
  · rfl

variable (points : Array (Point h))

private def digest (v : Series.Bucket c h k) (i : Point h) :=
  match (Series.Bucket.locations v)[Series.index h i]? with
  | some a =>
    if Series.index h (Series.Bucket.coordinates v)[a.val] = Series.index h i then
      Proof.Seed.RowHash.digest n id (c := c) (h := h)
        (Vector.ofFn fun j : Fin k => (Series.Bucket.data v)[j.val][a.val]) (salt i)
    else Compact.leaf publicHash (3*n) id (payload x salt i)
  | none => Compact.leaf publicHash (3*n) id (payload x salt i)

private def bank (images : Table (Series.Bucket c h k) 4) (i : Point h) :=
  digest n id x salt (images.get (select i)) i

private theorem bank_eq : bank n id x salt (Table.build (Series.gather x points)) =
    Compact.leaf publicHash (3*n) id ∘ payload x salt := by
  funext i
  rw [bank,Table.get_build,digest,Function.comp_apply]
  split
  · rename_i a _
    split
    · rename_i e
      have eq : (Series.Bucket.coordinates (Series.gather x points (select i)))[a.val] = i :=
        (Adjacent.order (h+4)).symm.injective (Fin.ext e)
      have atIndex {m : Nat} {α : Type} (f : Fin m → α) : (Vector.ofFn f).get = f :=
        funext fun j => Vector.getElem_ofFn j.isLt
      rw [Proof.Seed.RowHash.digest_eq,atIndex]
      simp only [Series.cell,eq,payload,Series.matrix]
    · rfl
  · rfl

variable (extra : Nat) (ls : List Layer)

private def serve (tree : Spine.Store h) :=
  let need := (Spine.needed tree points.toList).toArray
  let images := Table.build (Series.gather x need)
  let root := Spine.Store.use (3*n) id tree (bank n id x salt images)
  Compact.publish publicHash n id root (Series.read x salt images) extra [] ls

private theorem serve_eq :
    serve n id x salt points extra ls (retain n id x salt) =
      Compact.publish publicHash n id (Series.nodes n id x salt) (payload x salt) extra [] ls := by
  simp only [serve,bank_eq,retain_eq,Series.read_eq]

@[noinline] def commit : Series.Commitment :=
  let tree := retain n id x salt
  let root := Spine.Store.use (3*n) id tree (Compact.leaf publicHash (3*n) id ∘ payload x salt)
  ⟨Compact.publish publicHash n id root (payload x salt) extra [] ls,
    fun qs pos => serve n id x salt (Series.points h qs pos) extra ls tree,
    by intro qs pos; dsimp only [root,tree]; rw [serve_eq,retain_eq]⟩

theorem first_eq :
    (commit n id x salt extra ls).first = (Series.commit n id x salt extra ls).first := by
  simp only [commit,Series.commit,retain_eq]

end Uxn.ZK.Transparent.Vertical

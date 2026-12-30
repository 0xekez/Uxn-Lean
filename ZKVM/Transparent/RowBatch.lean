import ZKVM.Transparent.Vertical
import ZKVM.Transparent.Commit

/-! Stream groups of base cosets into row roots. Groups are contiguous
in Merkle order. Each group issues the same number of transforms as
the corresponding pass in the full digest cache. -/
namespace Uxn.ZK.Transparent.RowBatch
open Proof.Universal Proof.Universal.Geometry
open Proof.RO.Merkle (Index)
open Proof.Additive (Label select)
open Proof.Universal.Streaming (Setup)

variable {d c h k : Nat}

private def active (e : Index d → Label) (l : Label) :=
  (List.ofFn fun i => Adjacent.index (h := 4) (e (Adjacent.row d i))).contains
    (Adjacent.index (h := 4) l)

private theorem active_hit (e : Index d → Label) (i : Index d) :
    active e (e i) = true := by
  rw [active,List.contains_iff_mem]
  exact List.mem_ofFn.mpr ⟨Adjacent.index (h := d) i, by erw [Adjacent.row_index]⟩

variable (n : Nat) (p : Setup c h) (x : Tiles.Input p k) (salt : Point h → Bits)
  (ok : 3*n ≤ 2^32) (width : 64*((FieldAt c h).width/64) = (FieldAt c h).width)
  (align : 3*n%8 = 0) (plan : Branch.Plan (3*n) 0)

private def point (e : Index d → Label) (j : Index d) (i : Index h) : Point h :=
  Fin.append (m := h) (n := 4) i (e j)

private def leaf (e : Index d → Label) (v : Tiles.Buffers h) (j : Index d)
    (i : Fin (2^h)) :=
  Tiles.close n salt v (point e j (Adjacent.row h i))

include ok width in
private theorem leaf_eq (e : Index d → Label) (j : Index d) (i : Index h) :
    leaf n salt e (Tiles.hash n p x (active e)) j (Adjacent.index (h := h) i) =
      Compact.leaf publicHash (3*n) 0 (Compact.payload p x.data salt (point e j i)) := by
  erw [leaf,Adjacent.row_index,Tiles.close_eq n p x _ salt ok width]
  rw [point,Vertical.label_eq,active_hit]

@[noinline] private def chunk (e : Index d → Label) : Spine.Row (3*n) h :=
  let v := Tiles.hash n p x (active e)
  Spine.reduce plan (d := d) fun j =>
    Spine.make align (fun i => Compact.payload p x.data salt (point e j i))
      (leaf n salt e v j) (leaf_eq n p x salt ok width e j)

include ok width in
private theorem chunk_eq (e : Index d → Label) (i : Index h) :
    Spine.get (chunk n p x salt ok width align plan e) i =
      (Compact.collect publicHash (3*n) 0 d (fun j =>
        Compact.leaf publicHash (3*n) 0 (Compact.payload p x.data salt (point e j i)))).digest := by
  rw [chunk,Spine.reduce_eq]
  apply congrArg (fun f => (Compact.collect publicHash (3*n) 0 d f).digest)
  funext j
  exact Spine.make_eq align _ _ (leaf_eq n p x salt ok width e j) i

variable (m : Nat)

private def accumulate : {d : Nat} → (Index d → Label) → Spine.Row (3*n) h
  | 0, e => chunk n p x salt ok width align plan e
  | d+1, e =>
    if d+1 ≤ m then chunk n p x salt ok width align plan e
    else Spine.merge plan
      (accumulate (fun i => e (Fin.cons false i))) (accumulate (fun i => e (Fin.cons true i)))

private theorem accumulate_eq (e : Index d → Label) (i : Index h) :
    Spine.get (accumulate n p x salt ok width align plan m e) i =
      (Compact.collect publicHash (3*n) 0 d (fun j =>
        Compact.leaf publicHash (3*n) 0 (Compact.payload p x.data salt (point e j i)))).digest := by
  induction d with
  | zero => rw [accumulate,chunk_eq]
  | succ d ih =>
    rw [accumulate]
    split
    · exact chunk_eq ..
    · rw [Spine.merge_eq,ih,ih,Compact.collect]; rfl

/-- A chunk shares one traversal of the base columns. -/
def chunks (limit : Nat) : Nat → Nat
  | 0 => 1
  | j+1 => if j+1 ≤ limit then 1 else 2 * chunks limit j

theorem chunkCount (j : Nat) : chunks m j = 2^(j-m) := by
  induction j with
  | zero => simp [chunks]
  | succ j ih =>
    rw [chunks]
    split
    · next e => rw [Nat.sub_eq_zero_of_le e, Nat.pow_zero]
    · rw [ih, show j+1-m = j-m+1 by omega, Nat.pow_succ, Nat.mul_comm]

theorem passes : chunks (4-min 4 (h-17)) 4 = Tiles.passes h := by
  rw [chunkCount,Tiles.passes]
  congr 1
  omega

/-- A full packed tree avoids fifteen additional projections per query
on the widest layer. Its 64-leaf pages need one digest per leaf and
fewer than two more per page. Keep them up to 512 MiB of digest bytes. -/
def use (bits h : Nat) :=
  Vertical.use bits h ∧ 512*2^20 < (2^(h+4)+2*2^(h+4-6))*(bits/8)

instance (bits h : Nat) : Decidable (use bits h) := by unfold use; infer_instance

def retain : Spine.Store h :=
  if yes : use (3*n) h ∧ 64*((FieldAt c h).width/64) = (FieldAt c h).width then
    let p' := Branch.plan (3*n) 0 yes.1.1.1 yes.1.1.2.1
    Spine.upper p' (accumulate n p x salt (yes.1.1.1.trans (by decide)) yes.2 yes.1.1.2.1
      p' (4-min 4 (h-17)) (d := 4) id)
  else .full (Tiles.nodes n p x salt)

theorem retain_eq :
    Spine.Store.use (3*n) 0 (retain n p x salt) (Compact.leaf publicHash (3*n) 0 ∘ Compact.payload p x.data salt) =
      Tiles.nodes n p x salt := by
  rw [retain]
  split
  · rw [Tiles.nodes_eq,Compact.nodes_eq]
    apply Spine.upper_eq
    funext i
    rw [accumulate_eq]
    rfl
  · rfl

/-- The resulting count includes duplicates in the request list. -/
theorem projected (ps : List (Point h)) :
    (Spine.needed (retain n p x salt) ps).length =
      (if use (3*n) h ∧ 64*((FieldAt c h).width/64) = (FieldAt c h).width then 16 else 1)*ps.length := by
  rw [retain]
  split
  · simp only [Spine.upper,Spine.needed]
    induction ps with
    | nil => simp
    | cons u ps ih =>
      rw [List.flatMap_cons,List.length_append,List.length_ofFn,ih,List.length_cons]
      omega
  · simp only [Spine.needed,one_mul]

end Uxn.ZK.Transparent.RowBatch

import ZKVM.Transparent.Panels
import ZKVM.Proof.Segmented.Mix

/-! Store the coefficients of each quotient piece. The second piece
needs just two translates of the first. Neither piece needs a full
public evaluation table while we are forming the next one. -/
namespace Uxn.ZK.Transparent.Series
open Proof.Universal
open Proof.Universal.Geometry
open Proof.Universal.Circuit
open Proof.Universal.Transform
open Proof.Universal.Streaming (Setup Pair)
open Proof.Additive (Table Label select localIndex label second third unit)
open private Panels.residuals from ZKVM.Transparent.Panels
open private Proof.Universal.Engine.extract Proof.Universal.Engine.divide
  from ZKVM.Proof.Universal.Pieces

variable {c h k l s n : Nat}

def coefficients (p : Setup c h) (a b : Cells c h) : Pair c h :=
  (wordForward p.left a,wordForward p.right b)

def sample (p : Setup c h) (x : Pair c h) (j : Label) : Cells c h :=
  let t := p.targets.get j
  wordInverse t.2 t.1 x.1 x.2

def grid (p : Setup c h) (x : Pair c h) : Buffer c h :=
  Table.build (sample p x)

theorem grid_coefficients (p : Setup c h) (a b : Cells c h) :
    grid p (coefficients p a b) = normalizedFreeze p a b := by
  simp only [grid,coefficients,wordForward_eq,normalizedFreeze]
  apply congrArg Table.build
  funext j
  rw [sample, wordInverse_eq]

private def extract (left : Setup c h) (low : Pair c h) (q : DataAt c h) (i : Fin 4) :=
  let pt := label c 0 (h+1) (unit i)
  let inv := ((Proof.Constraint.subspace c 0 (h+1)).vanish (pt-0))⁻¹
  Proof.Universal.Engine.divide inv (sample left low (unit i)) (q pt)

private theorem extract_eq (p : Setup c h) (a b : Cells c h) (q : DataAt c h) (i : Fin 4) :
    extract p (coefficients p a b) q i =
      Proof.Universal.Engine.extract (normalizedFreeze p a b) (q (label c 0 (h+1) (unit i))) i := by
  rw [← grid_coefficients]
  simp only [extract,Proof.Universal.Engine.extract,grid,Table.get_build]

def pieces (left right : Setup c h) (q : DataAt c h) (mask : Cells c h) : Pair c h × Pair c h :=
  let low := coefficients left (q 0) mask
  (low,coefficients right (extract left low q 0) (extract left low q 1))

theorem pieces_eq (left right : Setup c h) (q : DataAt c h) (mask : Cells c h) :
    (grid left (pieces left right q mask).1, grid right (pieces left right q mask).2) =
      Engine.fastPieces left right q mask := by
  simp only [pieces,grid_coefficients,extract_eq,Engine.fastPieces,Task.spawn]

/-- Keep just the coefficient bytes once a complete quotient would
otherwise retain millions of full binary tree nodes. -/
inductive Stored (c h : Nat) where
  | tree (x : Pair c h)
  | octets (lo hi : ByteArray)

open Proof.Segmented

@[noinline] def Stored.save (compact : Bool) (x : Pair c h) : Stored c h :=
  if compact then
    let w := (FieldAt c h).width
    .octets (Packed.pack (w := w) (d := h) x.1) (Packed.pack (w := w) (d := h) x.2)
  else .tree x

@[noinline] def Stored.get : Stored c h → Pair c h
  | .tree x => x
  | .octets a b =>
    let w := (FieldAt c h).width
    (Packed.unpack w h a,Packed.unpack w h b)

theorem Stored.get_save (compact : Bool) (x : Pair c h) :
    (Stored.save compact x).get = x := by
  unfold Stored.save
  split
  · simp only [Stored.get]
    erw [Packed.unpack_pack,Packed.unpack_pack]
  · rfl

structure Result (c h s : Nat) where
  left : Setup c h
  right : Setup c h
  pairs : Vector (Stored c h × Stored c h) s
  blind : Pair c h

variable (p : Setup c h) (d : Result c h s)

def expand : Outputs c h s :=
  ⟨Vector.ofFn fun j => (grid d.left d.pairs[j.val].1.get,grid d.right d.pairs[j.val].2.get),
    grid p d.blind⟩

def values (j : Fin (s*2+1)) (t : Label) :=
  if lt : j.val < s*2 then
    let pair := d.pairs[j.val/2]'(by omega)
    if j.val%2 = 1 then sample d.right pair.2.get t else sample d.left pair.1.get t
  else sample p d.blind t

theorem values_eq (j : Fin (s*2+1)) (i : Point h) :
    (values p d j (select i)).get (localIndex i) = Streaming.commitBoard (expand p d) j i := by
  simp only [values,Streaming.commitBoard,Circuit.pack]
  split
  · split <;> simp_all only [decide_true,decide_false,outputsBoard,expand,Vector.getElem_ofFn,
      symbol,grid,Table.get_build]
  · simp only [symbol,expand,grid,Table.get_build]

variable (base : p = Proof.Segmented.Plan.base c h)
variable (source : Panels.Source c h k)
variable (v : Circuit n c h k l s) (alpha z : Scalar c h)
  (u : Fin (k+l) → Pair c h) (r : Circuit.Randomness c h k l s)

def build (method : Panels.Method v) : Result c h s :=
  let space := Proof.Constraint.subspace c 0 (h+1)
  let targets := label c 0 (h+1)
  let b := second c 0 (h+1)
  let left := Proof.Segmented.Plan.next space 0 b targets p
  let right := Proof.Segmented.Plan.next space b (third c 0 (h+1)) targets left
  let scores := Panels.residuals p u source v.slots (method alpha z).row
  let compact := decide (2^22 < 4*s*2^h)
  ⟨left,right,Gates.distribute 3
    (fun j =>
      let pair := pieces left right scores[j.val] (r.quotient j)
      (Stored.save compact pair.1,Stored.save compact pair.2)),coefficients p r.left r.right⟩

include base in
theorem build_eq (method : Panels.Method v) (ok : source = Panels.view p (u ∘ Fin.castAdd l)) :
    expand p (build p source v alpha z u r method) = Panels.outputs p z u v alpha r := by
  subst source
  have shared : Proof.Segmented.Plan.next (Proof.Constraint.subspace c 0 (h+1)) 0
      (second c 0 (h+1)) (label c 0 (h+1)) p =
      Proof.Segmented.Plan.make (Proof.Constraint.subspace c 0 (h+1)) 0
        (second c 0 (h+1)) (label c 0 (h+1)) := by
    rw [base,Proof.Segmented.Plan.base,Proof.Segmented.Plan.next_eq,Proof.Segmented.Plan.make_eq]
  simp only [build,Panels.Reducer.eq_plain z (method alpha z),expand,shared,Stored.get_save,Proof.Segmented.Gates.distribute_eq,Vector.getElem_ofFn,pieces_eq,
    grid_coefficients,Panels.outputs,Stripe.generate_eq,wordFreeze_eq]

end Uxn.ZK.Transparent.Series

import ZKVM.Proof.Segmented.Rows
import ZKVM.Proof.Segmented.Coefficients.Index

/-! In any circuit with the translated-row locality property, only the
auxiliary columns are needed outside the current row. Keep those rows
addressable and evaluate every slot of a base row before releasing it. -/
namespace Uxn.ZK.Proof.Segmented.Windows
open Universal Proximity Geometry Transform Circuit Uxn.ZK.Proof.Additive
open Streaming (Setup target)
open private Rows.vector Rows.vector_get from ZKVM.Proof.Segmented.Rows

variable {c h k l s n : Nat}
abbrev Index (h : Nat) := Fin (2^h)

structure Layout (c h : Nat) where
  Data : Type
  Offset : Type
  store : Cells c h → Data
  offset : Index h → Offset
  read : Offset → Data → Scalar c h
  correct : ∀ (a : Cells c h) i, read (offset i) (store a) = a.get (Coset.addr h i)

def flat (c h : Nat) : Layout c h :=
  ⟨Vector (Scalar c h) (2^h),Index h,Rows.vector,id,fun i a => a[i.val],Rows.vector_get⟩

def packed (c h : Nat) : Layout c h :=
  let w := (FieldAt c h).width
  ⟨ByteArray,Nat,Packed.pack (w := w) (d := h),Packed.offset w h,Packed.load w,
    Packed.load_pack (w := w) (d := h)⟩

def storage (c h : Nat) : Layout c h :=
  if (FieldAt c h).width ≤ 64 then packed c h else flat c h

variable (layout : Layout c h) (p : Setup c h)

private def column (a : Streaming.Pair c h) (t : Scalar c h) :=
  let q := p.targets.get (target t)
  wordInverse q.2 q.1 a.1 a.2

@[noinline] private def prepare (x : Fin k → Streaming.Pair c h) (t : Scalar c h) :
    Vector layout.Data k :=
  Gates.distribute 4 fun j => layout.store (column p (x j) t)

private theorem get (x : Fin k → Streaming.Pair c h) (t : Scalar c h) (i : Index h) (j : Fin k) :
    (Rows.cache p x t).rows[i.val][j.val] = (column p (x j) t).get (Coset.addr h i) := by
  rw [Rows.cache_eq]
  unfold cosetCache
  dsimp only
  erw [Coset.rows_get]
  simp only [column,Streaming.slice,Stripe.generate_eq,Vector.getElem_ofFn]
  rfl

variable (v : Circuit n c h k l s) (alpha z : Scalar c h)
  (x : Fin (k+l) → Streaming.Pair c h) (t : Scalar c h)

@[noinline] private def row (data : Vector layout.Data k)
    (aux : Vector (Scalar c h) l) (i : Index h) : Vector (Scalar c h) (k+l) :=
  let off := layout.offset i
  (Vector.ofFn fun j : Fin k => layout.read off data[j.val]) ++ aux

private theorem row_eq (i : Index h) :
    row layout (prepare layout p (x ∘ Fin.castAdd l) t)
      (Rows.cache p (x ∘ Fin.natAdd k) t).rows[i.val] i =
      (Rows.cache p x t).rows[i.val] := by
  apply Vector.ext
  intro j hj
  change _ = (Rows.cache p x t).rows[i.val][(⟨j,hj⟩ : Fin (k+l)).val]
  rw [get]
  simp only [row,Vector.getElem_append,prepare,Gates.distribute_eq]
  split
  · simp only [Vector.getElem_ofFn,Layout.correct]
    rfl
  · next h' =>
    rw [get p _ _ i ⟨j-k,by omega⟩]
    congr 3
    unfold Function.comp
    apply congrArg x
    apply Fin.ext
    simp
    omega

private theorem translated (a : Fin s) (u : Scalar c h) (r : Fin (k+l) → Scalar c h)
    (i : Index h) :
    (v.gates alpha).run a u r (Fin.append (r ∘ Fin.castAdd l)
      (Rows.cache p (x ∘ Fin.natAdd k) t).rows[i.val].get) =
    (v.gates alpha).run a u r (fun j => (Rows.cache p x t).rows[i.val][j.val]) := by
  let w := (Rows.cache p x t).rows[i.val].get
  rw [v.localRight alpha a u r _ (w ∘ Fin.castAdd l)]
  apply congrArg
  funext j
  cases j using Fin.addCases with
  | left j =>
    rw [Fin.append_left]
    rfl
  | right j =>
    rw [Fin.append_right]
    exact (get p (x ∘ Fin.natAdd k) t i j).trans (get p x t i (Fin.natAdd k j)).symm

private def evaluate {slots : Fin s → Row h} (gate : Air (grid c slots) (Fin (k+l)))
    (plan : Evaluation z) (aux : Coset.Sample c h l) (r : Vector (Scalar c h) (k+l))
    (i : Index h) (a : Fin s) :=
  let j := Coset.shift (Adjacent.index (slots a)) i
  plan.run (gate.run a aux.points[i.val] r.get
    (Fin.append (r.get ∘ Fin.castAdd l) aux.rows[j.val].get)) * aux.den

@[noinline] def score {slots : Fin s → Row h} (gate : Air (grid c slots) (Fin (k+l))) :
    Vector (Cells c h) s :=
  let data := prepare layout p (x ∘ Fin.castAdd l) t
  let aux := Rows.cache p (x ∘ Fin.natAdd k) t
  let plan := Evaluation.prepare z
  let results := Gates.distribute 4 fun i : Index h =>
    Vector.ofFn (evaluate z gate plan aux (row layout data aux.rows[i.val] i) i)
  Vector.ofFn fun a => Coset.fill (d := h) fun i => results[i.val][a.val]

open private Geometry.score from ZKVM.Proof.Universal.Coset in
theorem score_eq :
    score layout p z x t (v.gates alpha) = Streaming.score (v.gates alpha) z p (Vector.ofFn x) t := by
  rw [Streaming.score,← Rows.cache_eq]
  apply Vector.ext
  intro a ha
  simp only [score,Gates.distribute_eq,Vector.getElem_ofFn,
    evalGroup,evaluate,row_eq,Evaluation.correct,Geometry.score]
  erw [Vector.getElem_ofFn]
  apply congrArg
  funext i
  rw [translated p v alpha x t]
  rfl

end Uxn.ZK.Proof.Segmented.Windows

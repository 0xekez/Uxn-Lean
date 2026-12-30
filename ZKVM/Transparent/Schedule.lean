import ZKVM.Transparent.Vertical
import ZKVM.Transparent.Graft

/-! Evaluate the last two commitments from coefficients, mix the
residuals in the three bases and restore just the requested rows. -/
namespace Uxn.ZK.Transparent.Series
open Proof.Universal
open Proof.Universal.Geometry
open Proof.Universal.Circuit
open Proof.Universal.Streaming (Setup Coefficients)
open Proof.Protocol (Layer)
open Proof.Segmented (Columns)
open private Compact.finish Compact.later Compact.last from ZKVM.Transparent.Prover

variable {n c h k l s : Nat}
variable (v : Circuit n c h k l s) (p : Setup c h) (x : Columns c h k)
  (r : Randomness c h k l s) (base : p = Proof.Segmented.Plan.base c h)
  (source : Panels.Source c h k) (correct : source = Panels.view p x.get)
  (method : Panels.Method v)

/-- Keep a materialized value across the commitment and residual passes.
A function-valued result would let the compiler repeat the preparation
of all columns when a consumer indexes just one. -/
inductive Aux (c h l : Nat) where
  | trees (v : Coefficients c h l)
  | packed (v : Vector (Stored c h) l)

def Aux.columns : Aux c h l → Columns c h l
  | .trees v => Columns.ofVector v
  | .packed entries => ⟨fun j => entries[j.val].get⟩

/-- As soon as the auxiliary columns would retain over 2^22 field
elements, save each pair of transforms separately. Limit the number
of live full-size trees while preparing this store. -/
@[noinline] def auxStore (t : PrivateRows c h l) (m : Fin l → Cells c h) : Aux c h l :=
  if 2*l*2^h ≤ 2^22 then .trees (Streaming.coefficients p t m)
  else
    let entries := Proof.Segmented.Gates.distribute (min 3 (20-h)) fun j : Fin l =>
      Stored.save true (coefficients p (materializeColumn (t j)) (m j))
    .packed entries

theorem auxStore_eq (t : PrivateRows c h l) (m : Fin l → Cells c h) :
    (auxStore p t m).columns = Columns.ofVector (Streaming.coefficients p t m) := by
  unfold auxStore
  split
  · rfl
  rw [Aux.columns]
  unfold Columns.ofVector
  apply congrArg Columns.mk
  funext j
  have get {α : Type} (v : Vector α l) : v.get j = v[j.val] := rfl
  simp only [Proof.Segmented.Gates.distribute_eq,Vector.getElem_ofFn,Stored.get_save,
    Streaming.coefficients,Stripe.generate_eq,get,coefficients]

private def finalLayers (b : Layer) (a : Commitment) (y : Columns c h l) :=
  let f := FieldAt c h
  let cells := x.join y
  let out := build p source v (f.read b.reply) (f.read a.first.reply) cells.get r method
  let q := Vertical.commit n 2 (values p out) (r.salt 2) (mixExtra n c h (k+l) s) [a.first,b]
  let word := compress p cells out q.first.reply
  let z := Crown.fold n c h (h+1) le_rfl [q.first,a.first,b] word.get
  reopen n v.plan q a b z

include base correct in
private theorem final_eq (b : Layer) (a : Commitment) (y : Coefficients c h l) :
    finalLayers v p x r source method b a (Columns.ofVector y) = Compact.last publicHash v p x r b a.first y := by
  have eq : source = Panels.view p ((x.join (Columns.ofVector y)).get ∘ Fin.castAdd l) := by
    rw [correct]
    simp only [Columns.join,Function.comp_def,Fin.append_left]
  have result := fun alpha z => build_eq p base source v alpha z _ r method eq
  simp only [finalLayers,Crown.fold_eq,reopen_eq]
  simp only [Vertical.first_eq,first_eq,matrix_eq,compress_eq,result,Compact.last]

@[noinline] private def useAux (b : Layer) (items : Aux c h l) :=
  let y := items.columns
  let a := Vertical.commit n 1 (fun j => sample p (y.get j)) (r.salt 1) (scalarExtra n c h) [b]
  finalLayers v p x r source method b a y

private def afterBase (b : Layer) (after : Scalar c h → PrivateRows c h l) :=
  let items := Engine.withAfter after ((FieldAt c h).read b.reply) fun t => auxStore p t r.aux
  useAux v p x r source method b items

include base correct in
private theorem after_eq (b : Layer) (after : Scalar c h → PrivateRows c h l) :
    afterBase v p x r source method b after = Compact.later publicHash v p x r b after := by
  simp only [afterBase,useAux,Engine.withAfter,auxStore_eq,final_eq v p x r base source correct method,Vertical.first_eq,first_eq,Compact.later]
  rw [← auxiliary_eq]
  rfl

variable (label : Bits) (d : Spine.Store h) (after : Scalar c h → PrivateRows c h l)

def finish :=
  let root := Spine.Store.use (3*n) 0 d
    (Compact.leaf publicHash (3*n) 0 ∘ Compact.payload p x (r.salt 0))
  let b := Compact.base publicHash n p x (r.salt 0) root label []
  Graft.restore p x n (r.salt 0) d label v.plan (afterBase v p x r source method b after)

include base correct in
theorem finish_eq :
    finish v p x r source method label d after =
      Compact.finish publicHash v p x r label
        (Spine.Store.use (3*n) 0 d (Compact.leaf publicHash (3*n) 0 ∘ Compact.payload p x (r.salt 0)))
        after := by
  simp only [finish,Graft.restore_eq,after_eq v p x r base source correct method,Compact.finish]

end Uxn.ZK.Transparent.Series

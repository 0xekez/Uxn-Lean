import ZKVM.Proof.Universal.Producer.Peripherals.Scan

/-! One scan primitive serves the argument table and both memory
orders. Zero factors require no exception or inversion. -/
namespace Uxn.ZK.Proof.Universal.Producer.Peripherals
open Compute Uxn.ZK.Proof.Stream Geometry Arithmetic AdjacentAir Adjacent

namespace Products
variable {c h : Nat} (z : Scalar c h) (v : Fin (2^h) → Scalar c h)

def trace : Writes.Trace (Scalar c h) h :=
  ⟨((List.ofFn v).scanl (fun p x => p * (z - x)) 1).toArray,by simp⟩

theorem first : (trace z v)[0] = 1 := by
  simp [trace,List.getElem_scanl]

theorem next (j : Fin (2^h)) :
    (trace z v)[j.val+1] = (trace z v)[j.val] * (z - v j) := by
  simp only [trace,Vector.getElem_mk,List.getElem_toArray,List.getElem_scanl]
  rw [List.take_succ_eq_append_getElem (by simp),List.getElem_ofFn,List.foldl_append]
  rfl

theorem loaded (j : Fin (2^h)) :
    Memory.load _ 0 (scan z (List.ofFn v)).toArray j = (trace z v)[j.val+1] := by
  simp [Memory.load,scan,trace]

theorem aux_eq : Writes.columns (trace z v) =
    ArgumentSlots.aux (scan z (List.ofFn v)).toArray := by
  funext i x
  simp only [ArgumentSlots.aux,Writes.columns,Writes.Trace.pair]
  split
  · subst i
    simp only [Fin.val_zero,Nat.add_zero,Memory.Prepared.priorProduct]
    split
    · rename_i eq
      simp only [eq,first]
    · rw [loaded]
      simp [Nat.sub_add_cancel (show 1 ≤ (index x).val by omega)]
  · simp only [loaded,show i.val = 1 by omega]

end Products

variable {I : Type} {e : Uxn.ZK.Proof.Stream.Source I} {u : Env I} {c h : I → Nat}
    {z : (i : I) → Scalar (c i) (h i)}
    {v : (i : I) → Fin (2^h i) → Scalar (c i) (h i)}

theorem products (d : Grid e u c h) (a : Value u (F c h) z)
    (tab : Batch.Column e (F c h) (fun i x => v i (index x))) :
    Batch.Matrix e (F c h) (fun i =>
      ArgumentSlots.aux (scan (z i) (List.ofFn (v i))).toArray) := by
  simp only [← Products.aux_eq]
  refine pairs d tab _ (fun _ => Products.first ..) ?_
  intro J y g j access prev _ data
  have arg : Value y (F (c ∘ g) (h ∘ g)) (fun i => v (g i) (j i)) :=
    data.congr fun i => by simp only [index_row]; rfl
  exact ((d.ready.pull access).mul prev ((a.pull access).sub arg)).eq
    fun i => (Products.next _ _ _).symm

theorem productsOfList (d : Grid e u c h) (a : Value u (F c h) z)
    {ys : (i : I) → List (Scalar (c i) (h i))}
    (len : ∀ i, (ys i).length = 2^h i)
    (tab : Batch.Column e (F c h) (fun i x =>
      Memory.load (2^h i) 0 (ys i).toArray (index x))) :
    Batch.Matrix e (F c h) (fun i => (ArgumentSlots.assignment (ys i)).after (z i)) := by
  refine (products d a tab).eq fun i => ?_
  rw [Memory.load_ok _ (len i)]
  rfl

end Uxn.ZK.Proof.Universal.Producer.Peripherals

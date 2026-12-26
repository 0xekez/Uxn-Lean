import ZKVM.Proof.TreeMachine.Events

/-! Generate the postorder event stream in a row pass after relocating
the leaves by bit reversal. -/
namespace Uxn.ZK.Proof.Traversal
open Compiler Compute Uxn.ZK.Proof.Stream RO.Merkle Batch

private theorem bound (xs : List (Bool × Bool)) (rest : List Bits) :
    (records (xs.foldl mark rest)).length ≤ 5*xs.length + (records rest).length := by
  induction xs generalizing rest with
  | nil => simp
  | cons x xs ih =>
    apply (ih _).trans
    cases x with
    | mk b c => cases b <;> simp [mark,merge] <;> omega

variable {I : Type} {e : Source I} {u : Env I}

private theorem markers {x y : I → Bits} (a : Computes u x) (b : Computes u y) :
    Computes u (fun i => records (((x i).zip (y i)).foldl mark [])) := by
  let z := fun i => (x i).zip (y i)
  have num : Count u (fun i => (z i).length) := by
    simpa [z] using a.length.min b.length
  have run : Computes u (fun i => records (((z i).take (z i).length).foldl mark [])) := by
    refine num.iterate (fun i t => records (((z i).take t).foldl mark []))
      (Computes.const _ []) ⟨_,(Poly.const 5).mul num.bound,?_⟩ ?_
    · intro i t _
      exact (bound _ _).trans (by simp)
    intro J d f t access idx lt prev
    have p := (a.pull access).atBit idx
    have q := (b.pull access).atBit idx
    refine (p.ite (((q.cons (Computes.const _ [])).cons true).pair prev)
      (Computes.const _ [])).congr fun j => ?_
    rw [List.take_succ_eq_append_getElem (lt j),List.foldl_append]
    have hj := lt j
    simp only [z,List.length_zip,lt_min_iff] at hj
    simp only [z,List.getElem_zip,List.getElem?_eq_getElem hj.1,
      List.getElem?_eq_getElem hj.2,Option.getD_some,List.foldl_cons,List.foldl_nil,mark]
    split <;> rfl
  simpa only [List.take_length] using run

theorem schedule {h : I → Nat} {v : (i : I) → Index (h i) → Bits}
    {t : (i : I) → Index (h i)}
    (rows : Batch.Table e v) (params : Params e u) (target : Computes u (fun i => List.ofFn (t i))) :
    Stream.Produces e (fun i => records (events (v i) (t i))) := by
  let w := fun i x => v i (flipIndex (h i) x)
  have table : Batch.Table e w := by
    refine rows.relocate params (fun i => flipIndex (h i)) ?_ ?_
    · exact fun _ _ _ addr _ => addr.reverse.congr fun _ => (reversed _).symm
    · intro J d f x access addr data
      exact data.congr fun _ => by simp [w,flipIndex]
  let out := fun i x => records (chunk (w i x) (List.ofFn (flipIndex (h i) x))
    (List.ofFn (t i)) [])
  have pass : Stream.Produces e (fun i => (order (h i)).flatMap (out i)) := by
    refine table.emit params ?_
    intro J d f x access addr data
    exact (data.cons false).pair (markers (addr.reverse.congr fun _ => (reversed _).symm)
      (target.pull access))
  refine pass.congr fun i => ?_
  have eq := expand (v i) (t i) []
  rw [List.append_nil] at eq
  rw [← eq]
  simp only [leaves,List.flatMap_map,records,List.flatMap_assoc,out,w]

end Uxn.ZK.Proof.Traversal

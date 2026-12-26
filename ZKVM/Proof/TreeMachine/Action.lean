import ZKVM.Proof.TreeMachine.Stack
import ZKVM.Proof.TreeMachine.Chunk

/-! One event requires exactly one node hash. The rest of the
transition is deterministic processing of short strings. -/
namespace Uxn.ZK.Proof.Traversal
open Compiler Compute Uxn.ZK.Proof.Stream

variable {I : Type} {u : Env I} {s : I → Stack} {x : I → Bits}

private theorem pop (input : Computes u (fun i => dump (s i))) :
    Computes u (fun i => pair (pair (top (s i)).1 (top (s i)).2) (dump (s i).tail)) := by
  apply input.empty.cases
  · refine (Computes.const _ (pair (pair [] []) [])).congr fun i => ?_
    have eq := i.property
    cases h : s i.val with
    | nil => rfl
    | cons v tail =>
      have : (dump (s i.val)).length = 0 := List.length_eq_zero_iff.mpr (List.isEmpty_iff.mp eq)
      simp [h,dump] at this
  · refine (input.on _).congr fun i => ?_
    have eq := i.property
    cases h : s i.val with
    | nil => simp [h,dump] at eq
    | cons v tail => rfl

private theorem sized (p : Computes u x) : Computes u (fun i => Protocol.sized (x i)) :=
  ((single_params u).get p).sized.local

theorem action {n id : I → Nat} (mode : Cost.Access) (g : I → Oracle)
    (width : Count u n) (label : Count u id) (state : Computes u (fun i => dump (s i)))
    (row : Computes u x) :
    Calls (single u) mode g (fun i => dump (step (n i) (id i) (s i,g i) (x i)).1)
      (fun i => (step (n i) (id i) (s i,g i) (x i)).2) := by
  have a := pop state
  have b := pop a.second
  have branch := row.head (fun z => z.getD false)
  have side := row.tail.head (fun z => z.getD false)
  have data : Computes u (fun i => (node (s i) (x i)).encode) := by
    refine (branch.ite (((sized b.first.first).append a.first.first).cons true)
      (row.tail.cons false)).congr fun i => ?_
    unfold node bit
    split <;> rfl
  have p : Computes u (fun i => path (s i) (x i)) :=
    branch.ite (side.ite (b.first.first.chunk.append a.first.second)
      (a.first.first.chunk.append b.first.second)) row.tail.chunk
  have left : Computes u (fun i => dump (rest (s i) (x i))) := by
    refine (branch.ite b.second state).congr fun i => ?_
    unfold rest bit
    split <;> rfl
  have params := single_params u
  have ask := Calls.hash (node := fun i => node (s i) (x i)) mode g
    (params.counter width) (params.counter label) (params.get data)
  exact ask.map fun _ l root => (root.pair ((params.get p).pull l)).pair
    ((params.get left).pull l)

end Uxn.ZK.Proof.Traversal

import ZKVM.Proof.Universal.Producer.Peripherals.Route
import ZKVM.Proof.Universal.Producer.Peripherals.Products

/-! Construct the committed argument column and its challenged
adjacent product pair from the requests in the CPU row stream. -/
namespace Uxn.ZK.Proof.Universal.Producer.Peripherals
open Compute Uxn.ZK.Proof.Stream Geometry Arithmetic AdjacentAir Arguments
open Uxn.ZK.Proof.Sources (Header)

variable {I : Type} {e : Uxn.ZK.Proof.Stream.Source I} {u : Env I} {c h n k : I → Nat}
    {x : I → PublicInput} {v : Cores c h k x} {s : Sources c h k}

theorem arguments (grid : Grid e u c h) (head : Header e n x) (cols : Count u k)
    (inp : Input e u v s) (len : ∀ i, (s i).requests.length = 2^h i)
    (report : ∀ i j, ArgumentSlots.Reports ((v i).args.map (read (s i).rows j))
      ((s i).requests[j.val]?.getD none))
    (sub : ∀ i, ((s i).requests.filterMap id).Sublist (table (x i)))
    (fits : ∀ i, (table (x i)).length ≤ 2^h i) :
    Assignment e u (fun i => ArgumentSlots.witness (c i) (h i) (x i) (s i).requests) := by
  let rs := fun i => (s i).requests
  let xs := fun i => ArgumentSlots.fill (table (x i)) (rs i)
  let ys := fun i => (xs i).map (ArgumentSlots.encode (F c h i) (x i).logSteps)
  have size (i : I) : (ys i).length = 2^h i :=
    (List.length_map _).trans ((Argument.filled_length _ _).trans (len i))
  have data := Argument.requests grid cols inp report
  have placed := Argument.route grid head (rs := rs) len sub fits data
  have tab : Batch.Column e (F c h) (fun i (a : Geometry.Row (h i)) =>
      Memory.load (2^h i) 0 (ys i).toArray (Adjacent.index a)) := by
    refine Batch.Table.map placed grid.params ?_
    intro J z g a access _ bits
    refine (Value.read (grid.ready.width.pull access) bits).eq ?_
    intro i
    change (F c h (g i)).read (Argument.value _
      ((xs (g i))[(Adjacent.index (a i)).val]?.getD none)) = _
    simp only [Argument.value_read,Memory.load,List.getElem?_toArray,ys,List.getElem?_map]
    cases (xs (g i))[(Adjacent.index (a i)).val]? <;> rfl
  constructor
  · refine Batch.Table.map tab grid.params ?_
    intro J z g a _ _ bits
    refine bits.congr fun i => ?_
    simp only [Batch.row,blocks,List.ofFn_succ,List.ofFn_zero,List.flatten_cons,List.flatten_nil,
      List.append_nil]
    rfl
  · intro J b w g a l p access alpha
    exact productsOfList (grid.pull l p access) alpha (ys := fun i => ys (g i)) (fun i => size (g i))
      (Batch.Table.pull tab l)

end Uxn.ZK.Proof.Universal.Producer.Peripherals

import ZKVM.Proof.Universal.Limits
import ZKVM.Proof.Universal.Producer.Shape
import ZKVM.Proof.Universal.Checker.Controller

/-! Charge the actual argument table to the public input, including
one terminator per string. The prover clock is linear in long streams.
The quadratic-in-steps bound used for privacy alone would not suffice. -/
namespace Uxn.ZK.Proof.Universal.Producer
open Compute Uxn.ZK.Proof.Stream Sources

theorem cells_bound (x : PublicInput) : (Arguments.table x).length ≤ (events x.args).length := by
  let cost := fun (i : Nat) => (((x.args[i]?).getD "").toUTF8.data.size+1)
  let t := min x.steps x.args.length
  have parts : (Arguments.table x).length = ∑ i ∈ Finset.range t, min x.steps (cost i) := by
    simp only [Arguments.table,List.length_flatten,List.map_ofFn,List.sum_ofFn,
      List.getElem?_toArray,List.size_toArray,Function.comp_def,Arguments.chunk,List.length_ofFn]
    rw [Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [dif_pos (Finset.mem_range.mp hi)]
    rfl
  have bytes : (events x.args).length = ∑ i ∈ Finset.range x.args.length, cost i := by
    have eq (a : List String) : events a = (a.map symbols).flatten := List.flatMap_def ..
    rw [eq,List.length_flatten]
    conv_lhs => rw [← List.ofFn_get x.args]
    rw [List.map_ofFn,List.map_ofFn,List.sum_ofFn,Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun i hi => ?_
    have lt := Finset.mem_range.mp hi
    simp [cost,symbols,lt]
  rw [parts,bytes]
  exact (Finset.sum_le_sum (fun i _ => min_le_right x.steps (cost i))).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (min_le_right ..))
      (fun _ _ _ => Nat.zero_le _))

variable {I : Type} {e : Source I} {n : I → Nat} {x : I → PublicInput}

theorem gridFits (head : Header e n x) (steps : Fits e.toClock (fun i => (x i).steps)) :
    Fits e.toClock (fun i => 2^(Limits.depth (n i) (x i)+4)) := by
  have args : Fits e.toClock (fun i => (Arguments.table (x i)).length) :=
    (Stream.Produces.rows (xs := fun i => events (x i).args) (f := fun _ => token) head.arguments).mono
      fun i => cells_bound (x i)
  have two := (Poly.const 2 : Poly e.scale _)
  have size := ((Poly.const 4).mul head.security.poly).add (Poly.const 1)
  have masks := (two.mul size).mul (two.mul ((two.mul size).add (Poly.const 5)))
  have clock := Fits.left two ((Fits.const 65536).add (Fits.left (Poly.const 16) steps))
  have cells := Fits.left two (args.add (.const 1))
  refine (((clock.add (.small masks)).add cells).mul (Poly.const 16)).mono ?_
  intro i
  rw [Nat.pow_add]
  exact Nat.mul_le_mul_right 16 (Limits.grid_bound (n i) (x i))

theorem outputStream : Stream.Produces Sources.prove (fun i => Code.bits (Sources.outputs i)) :=
  Tracing.output (n := Prod.fst) (r := Prod.snd) prove_header.1 prove_steps prove_header.2

end Uxn.ZK.Proof.Universal.Producer

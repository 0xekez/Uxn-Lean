import ZKVM.Proof.Universal.AdjacentAir.ArgumentSlots.Link
import ZKVM.Proof.Universal.AdjacentAir.Memory.Generate

/-! Concrete argument lookup witness. The first array is shared by
the base column and the scan. The scan is materialized exactly once
when the prover learns the challenge. -/
namespace Uxn.ZK.Proof.Universal.AdjacentAir.ArgumentSlots
open Geometry Cpu.Air Arguments
variable {c h : Nat} {x : PublicInput} {rs : Requests}

def base (data : Array (Scalar c h)) : Before c h := fun _ a =>
  Memory.load _ 0 data (Adjacent.index a)

def aux (data : Array (Scalar c h)) : After c h :=
  let v := Memory.load (2^h) 0 data
  fun i a =>
    let j := Adjacent.index a
    if i = 0 then Memory.Prepared.priorProduct v j else v j

def running (data : List (Scalar c h)) (z : Scalar c h) := (scan z data).toArray

def assignment (data : List (Scalar c h)) : Circuit.Witness c h 1 2 :=
  ⟨base data.toArray,Memory.Prepared.stage (running data) aux⟩

theorem value_base (data : Array (Scalar c h)) (i : Fin (2^h)) :
    value (base data) i = Memory.load _ 0 data i := by
  simp [value,read,base]

theorem value_assignment {data : List (Scalar c h)} (len : data.length = 2^h) :
    List.ofFn (value (assignment data).before) = data := by
  have same : value (assignment data).before = Memory.load (2^h) 0 data.toArray :=
    funext (value_base data.toArray)
  rw [same,Memory.load_ok _ len]

theorem connected (data : Array (Scalar c h)) : Connected (aux data) := by
  constructor
  · simp [left,read,aux,Memory.Prepared.priorProduct,Adjacent.start]
  · intro i next
    simp [right,left,read,aux,Memory.Prepared.priorProduct]

theorem right_assignment (z : Scalar c h) {data : List (Scalar c h)} (len : data.length = 2^h) :
    List.ofFn (right ((assignment data).after z)) = scan z data := by
  have same : right ((assignment data).after z) = Memory.load (2^h) 0 (scan z data).toArray := by
    funext i
    simp [right,assignment,Memory.Prepared.stage,read,running,aux]
  rw [same]
  exact Memory.load_ok _ (((scan_law _).1 z data).1.trans len)

theorem valid (z : Scalar c h) {data : List (Scalar c h)} (len : data.length = 2^h)
    (perm : data.Perm (expected (FieldAt c h) x h)) :
    (layout c h x z).air.Valid (Fin.append (assignment data).before ((assignment data).after z)) := by
  rw [valid_iff,value_assignment len,right_assignment _ len,← product_perm z perm]
  exact ⟨connected _,((scan_law _).1 z data).2⟩

def witness (c h : Nat) (x : PublicInput) (rs : Requests) : Circuit.Witness c h 1 2 :=
  assignment ((fill (table x) rs).map (encode (FieldAt c h) x.logSteps))

theorem linked (c : Nat) (size : rs.length = 2^h) (bound : (table x).length ≤ 2^h)
    (sub : (rs.filterMap id).Sublist (table x)) :
    Linked (witness c h x rs).before x.logSteps rs := by
  have aligned := (fill_ok sub (bound.trans_eq size.symm)).1
  refine ⟨size,fun i p eq => ?_⟩
  have lt : i.val < rs.length := i.isLt.trans_eq size.symm
  have lt' := lt.trans_eq aligned.length_eq
  rw [List.getElem?_eq_getElem lt,Option.some.injEq] at eq
  have placed : (fill (table x) rs)[i.val] = some p :=
    (List.forall₂_iff_get.mp aligned).2 i.val lt lt' p eq
  have inside : p ∈ rs.filterMap id :=
    List.mem_filterMap.mpr ⟨_,List.getElem_mem lt,eq⟩
  refine ⟨Arguments.bounds (sub.subset inside),?_⟩
  rw [witness,assignment]
  simp only [value_base,Memory.load,List.getElem?_toArray,List.getElem?_map,
    List.getElem?_eq_getElem lt',placed,Option.map_some,Option.getD_some,encode]

theorem complete (size : rs.length = 2^h) (bound : (table x).length ≤ 2^h)
    (sub : (rs.filterMap id).Sublist (table x)) (z : Scalar c h) :
    let t := witness c h x rs
    Linked t.before x.logSteps rs ∧ (layout c h x z).air.Valid (Fin.append t.before (t.after z)) := by
  obtain ⟨aligned,perm⟩ := fill_ok sub (bound.trans_eq size.symm)
  rw [size] at perm
  refine ⟨linked c size bound sub,valid z ?_ (perm.map (encode (FieldAt c h) x.logSteps))⟩
  rw [List.length_map,← aligned.length_eq,size]

end Uxn.ZK.Proof.Universal.AdjacentAir.ArgumentSlots

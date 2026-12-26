import ZKVM.Proof.Universal.AdjacentAir.Writes.Layout

/-!
One scan constructs all adjacent digest pairs. Its starting value and
recurrence uniquely determine the entire sequence. The last digest
is an evaluation of exactly the ordered list of emitted writes.
-/
namespace Uxn.ZK.Proof.Universal.AdjacentAir.Writes
open Geometry Proximity Cpu.Air Adjacent
variable {c h k : Nat}

def writes (xs : Samples h) := (List.ofFn xs).filterMap id

theorem length (xs : Samples h) : (writes xs).length ≤ 2^h :=
  (List.length_filterMap_le id _).trans_eq List.length_ofFn

abbrev Trace (K : Type) (h : Nat) := Vector K (2^h+1)

def Trace.pair {K : Type} (r : Trace K h) (i : Fin (2^h)) : Lane K 2 :=
  fun j => r[i.val+j.val]'(by omega)

variable (f : Binary) (alpha : f.K) (xs : Samples h)

@[noinline] def witness : Trace f.K h :=
  ⟨((List.ofFn xs).scanl (step f alpha) 1).toArray,by simp⟩

private theorem witness_at (i : Nat) (le : i ≤ 2^h) :
    (witness f alpha xs)[i] = ((List.ofFn xs).take i).foldl (step f alpha) 1 := by
  simp only [witness,Vector.getElem_mk,List.getElem_toArray,List.getElem_scanl]

theorem first : (witness f alpha xs)[0] = 1 := by
  rw [witness_at _ _ _ _ (Nat.zero_le _)]
  rfl

theorem next (i : Fin (2^h)) :
    (witness f alpha xs)[i.val+1] = step f alpha (witness f alpha xs)[i.val] (xs i) := by
  rw [witness_at _ _ _ _ i.isLt,witness_at _ _ _ _ i.isLt.le]
  rw [List.take_succ_eq_append_getElem (by simp),
    List.getElem_ofFn,List.foldl_append]
  rfl

theorem last : (witness f alpha xs)[2^h] = digest f alpha (writes xs) := by
  rw [witness_at _ _ _ _ le_rfl,List.take_of_length_le List.length_ofFn.le,
    digest,writes,List.foldl_filterMap]
  congr 1
  funext t w
  cases w <;> rfl

variable (events : Port (Scalar c h) k 10) (scan : Port (Scalar c h) k 2)
    (m : Matrix c h k) (ys : List Host.Write)

def Stored (u : Trace (Scalar c h) h) :=
  ∀ i, scan.run (read m i) = Trace.pair u i

private theorem stop_eq : (stop h).val + 1 = 2^h :=
  Nat.sub_add_cancel (Nat.two_pow_pos h)

theorem stored_iff (a : Scalar c h) : Stored scan m (witness (FieldAt c h) a xs) ↔
    Connected scan m ∧ (∀ i, after scan m i = step (FieldAt c h) a (before scan m i) (xs i)) := by
  let f := FieldAt c h
  let u := witness f a xs
  constructor
  · intro ok
    refine ⟨⟨?_,?_⟩,?_⟩
    · rw [before,ok]; exact first _ _ _
    · intro i next
      rw [after,before,ok,ok]
      rfl
    · intro i
      rw [before,after,ok]
      exact next _ _ _ _
  · rintro ⟨⟨init,link⟩,recurs⟩
    have state (j : Nat) (lt : j < 2^h) : before scan m ⟨j,lt⟩ = u[j] := by
      induction j with
      | zero => exact init.trans (first _ _ _).symm
      | succ j ih =>
        let i : Fin (2^h) := ⟨j,by omega⟩
        rw [← link i lt,recurs]
        exact (congrArg (fun p => step f a p (xs i)) (ih i.isLt)).trans (next f a xs i).symm
    intro i
    funext j
    fin_cases j
    · exact state i.val i.isLt
    · exact (recurs i).trans ((congrArg (fun p => step f a p (xs i))
        (state i.val i.isLt)).trans (next f a xs i).symm)

theorem final (a : Scalar c h) (ok : Stored scan m (witness (FieldAt c h) a xs)) :
    after scan m (stop h) = digest (FieldAt c h) a (writes xs) := by
  rw [after,ok]
  change (witness (FieldAt c h) a xs)[(stop h).val+1] = _
  simp only [stop_eq,last]

theorem checked_iff (a : Scalar c h) (typed : Linked events m xs) :
    (layout events scan a ys).air.Valid m ↔
    Stored scan m (witness (FieldAt c h) a xs) ∧
      digest (FieldAt c h) a (writes xs) = digest (FieldAt c h) a ys ∧ ys.length ≤ 2^h := by
  rw [valid_iff _ _ _ _ _ _ typed,← and_assoc,← stored_iff]
  exact and_congr_right fun ok => by rw [final xs scan m a ok]

theorem complete (a : Scalar c h) (typed : Linked events m xs) (ordered : writes xs = ys)
    (ok : Stored scan m (witness (FieldAt c h) a xs)) :
    (layout events scan a ys).air.Valid m :=
  (checked_iff xs events scan m ys a typed).mpr
    ⟨ok,congrArg (digest _ _) ordered,ordered ▸ length xs⟩

end Uxn.ZK.Proof.Universal.AdjacentAir.Writes

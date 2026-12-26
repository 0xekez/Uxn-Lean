import ZKVM.Proof.Universal.Producer.Peripherals.Requests

/-! Number the vacant rows by stable partition. The kth vacancy receives
the kth leftover cell, defaulting to an inactive packet. Restoring the
original addresses then gives exactly the committed placement. -/
namespace Uxn.ZK.Proof.Universal.Producer.Peripherals.Argument
open Compute Uxn.ZK.Proof.Stream Geometry Arithmetic AdjacentAir Arguments
open PublicData (key)
open ArgumentSlots (Requests merge fill leftover)

def grouped {A : Type} (r : A → Option Packet) (xs : List A) :=
  xs.filter (fun x => (r x).isNone) ++ xs.filter (fun x => !(r x).isNone)

theorem grouped_perm {A : Type} (r : A → Option Packet) (xs : List A) :
    (grouped r xs).Perm xs := List.filter_append_perm _ _

private theorem vacancy {A : Type} (r f : A → Option Packet)
    (xs : List A) (ys : Requests) (m : xs.map f = merge (xs.map r) ys) (j : Nat)
    (lt : j < (xs.filter (fun a => (r a).isNone)).length) :
    f ((xs.filter (fun a => (r a).isNone))[j]) = ys[j]?.getD none := by
  induction xs generalizing ys j with
  | nil => simp at lt
  | cons x xs ih =>
    rw [List.map_cons,List.map_cons] at m
    cases eq : r x with
    | some a =>
      rw [eq,merge,List.cons.injEq] at m
      simpa only [List.filter_cons,eq,Option.isNone_some,Bool.false_eq_true,if_false]
        using ih ys m.2 j (by simpa [eq] using lt)
    | none =>
      rw [eq,merge,List.cons.injEq] at m
      cases j with
      | zero =>
        simpa [eq,List.head?_eq_getElem?] using m.1
      | succ j =>
        have same := ih ys.tail m.2 j (by simpa [eq] using lt)
        simpa [eq] using same

private theorem present {A : Type} (r f : A → Option Packet)
    (xs : List A) (ys : Requests) (m : xs.map f = merge (xs.map r) ys)
    (a : A) (mem : a ∈ xs) (b : Packet) (someR : r a = some b) : f a = some b := by
  induction xs generalizing ys with
  | nil => simp at mem
  | cons x xs ih =>
    rw [List.map_cons,List.map_cons] at m
    cases eq : r x with
    | some c =>
      rw [eq,merge,List.cons.injEq] at m
      rcases List.mem_cons.mp mem with rfl|rest
      · exact m.1.trans (eq.symm.trans someR)
      · exact ih ys m.2 rest
    | none =>
      rw [eq,merge,List.cons.injEq] at m
      rcases List.mem_cons.mp mem with rfl|rest
      · simp [eq] at someR
      · exact ih ys.tail m.2 rest

theorem position_eq {A : Type} (r f : A → Option Packet)
    (xs : List A) (ys : Requests) (m : xs.map f = merge (xs.map r) ys)
    (j : Nat) (lt : j < (grouped r xs).length) :
    let a := (grouped r xs)[j]
    f a = if (r a).isNone then ys[j]?.getD none else r a := by
  let a := (grouped r xs)[j]
  have mem : a ∈ grouped r xs := List.getElem_mem _
  have inside := (grouped_perm r xs).mem_iff.mp mem
  change f a = if (r a).isNone then _ else r a
  cases eq : r a with
  | some b => exact present r f xs ys m a inside b eq
  | none =>
    have low : j < (xs.filter (fun a => (r a).isNone)).length := by
      by_contra! high
      have e := List.getElem_append_right (as := xs.filter (fun a => (r a).isNone))
        (bs := xs.filter (fun a => !(r a).isNone)) (i := j) (h₂ := lt) high
      have no : a ∈ xs.filter (fun a => !(r a).isNone) := by
        rw [show a = _ from e]
        exact List.getElem_mem _
      have := (List.mem_filter.mp no).2
      simp [eq] at this
    have same : a = (xs.filter (fun x => (r x).isNone))[j] := List.getElem_append_left low
    exact (congrArg f same).trans (vacancy r f xs ys m j low)

variable {h : Nat} (rs : Requests)

def item (a : Geometry.Row h) := rs[(Adjacent.index a).val]?.getD none

def order (h : Nat) (rs : Requests) := grouped (item rs) (Batch.order h)

theorem perm : (order h rs).Perm (Batch.order h) := grouped_perm _ _

@[simp] theorem order_length : (order h rs).length = 2^h :=
  (perm rs).length_eq.trans (Batch.length _)

def atIndex (j : Fin (2^h)) := (order h rs)[j.val]'(by simp)

theorem atIndex_list : List.ofFn (atIndex (h := h) rs) = order h rs := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp [atIndex]

theorem item_list (sz : rs.length = 2^h) : (Batch.order h).map (item rs) = rs := by
  change (List.ofFn (Adjacent.row h)).map (item rs) = rs
  rw [List.map_ofFn]
  refine Eq.trans ?_ (Memory.load_ok none sz)
  apply congrArg List.ofFn
  funext i
  change item rs (Adjacent.row _ i) = _
  simp [item,Memory.load]

def unused (xs : List Packet) := leftover xs (rs.filterMap id)

theorem filled_length (xs : List Packet) :
    (fill xs rs).length = rs.length := (ArgumentSlots.contains rs _).length_eq.symm

theorem at_position (xs : List Packet) (sz : rs.length = 2^h) (j : Fin (2^h)) :
    let a := atIndex rs j
    item (fill xs rs) a =
      if (item rs a).isNone then (unused rs xs)[j.val]? else item rs a := by
  let ys := (unused rs xs).map some ++ List.replicate (rs.length-xs.length) none
  have m : (Batch.order h).map (item (fill xs rs)) = merge ((Batch.order h).map (item rs)) ys := by
    rw [item_list _ ((filled_length rs xs).trans sz),item_list _ sz]
    rfl
  have val : ys[j.val]?.getD none = (unused rs xs)[j.val]? := by
    by_cases lo : j.val < (unused rs xs).length
    · simp only [ys,List.getElem?_append_left (by simpa using lo :
        j.val < ((unused rs xs).map some).length),List.getElem?_map,List.getElem?_eq_getElem lo]
      rfl
    · rw [List.getElem?_eq_none (le_of_not_gt lo)]
      unfold ys
      rw [List.getElem?_append_right (by simpa using le_of_not_gt lo),List.getElem?_replicate]
      split <;> rfl
  have lt : j.val < (order h rs).length := by simp
  exact (position_eq (item rs) (item (fill xs rs)) (Batch.order h) ys m _ lt).trans
    (by rw [val]; rfl)

end Uxn.ZK.Proof.Universal.Producer.Peripherals.Argument

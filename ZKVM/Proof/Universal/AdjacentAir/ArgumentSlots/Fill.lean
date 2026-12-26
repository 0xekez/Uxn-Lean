import ZKVM.Proof.Universal.Arguments

/-! Remove a sublist from the public argument stream in one forward
pass. Each skipped packet consumes one vacant physical row. All other
vacant rows are padded by an inactive packet. -/
namespace Uxn.ZK.Proof.Universal.AdjacentAir.ArgumentSlots
open Arguments

abbrev Requests := List (Option Packet)

def leftover : List Packet → List Packet → List Packet
  | [], _ => []
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys =>
    if x = y then leftover xs ys else x :: leftover xs (y :: ys)

def skipRev : List Packet → List Packet → List Packet → List Packet
  | [], _, acc => acc.reverse
  | x :: xs, [], acc => acc.reverse ++ x :: xs
  | x :: xs, y :: ys, acc =>
    if x = y then skipRev xs ys acc else skipRev xs (y :: ys) (x :: acc)

private theorem skipRev_eq (xs ys acc : List Packet) :
    skipRev xs ys acc = acc.reverse ++ leftover xs ys := by
  induction xs generalizing ys acc with
  | nil => simp [skipRev,leftover]
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      rw [skipRev,leftover]
      split <;> simp [ih]

def subtract (xs ys : List Packet) := skipRev xs ys []

@[csimp] theorem leftover_eq : leftover = subtract := by
  funext xs ys
  simp [subtract,skipRev_eq]

theorem leftover_perm {xs ys : List Packet} (sub : ys.Sublist xs) :
    (ys ++ leftover xs ys).Perm xs := by
  induction xs generalizing ys with
  | nil => obtain rfl := List.sublist_nil.mp sub; exact .rfl
  | cons x xs ih =>
    cases ys with
    | nil => exact .rfl
    | cons y ys =>
      by_cases eq : x = y
      · subst y
        rw [leftover,if_pos rfl,List.cons_append]
        exact (ih (List.cons_sublist_cons.mp sub)).cons _
      · rw [leftover,if_neg eq]
        have tail : (y :: ys).Sublist xs := by
          rcases List.sublist_cons_iff.mp sub with ok|⟨_,same,_⟩
          · exact ok
          · exact False.elim (eq (List.cons.inj same).1.symm)
        exact List.perm_middle.trans ((ih tail).cons _)

def merge : Requests → Requests → Requests
  | [], _ => []
  | some p :: rs, ys => some p :: merge rs ys
  | none :: rs, ys => ys.head?.getD none :: merge rs ys.tail

def mergeRev : Requests → Requests → Requests → Requests
  | [], _, acc => acc.reverse
  | some p :: rs, ys, acc => mergeRev rs ys (some p :: acc)
  | none :: rs, ys, acc => mergeRev rs ys.tail (ys.head?.getD none :: acc)

private theorem mergeRev_eq (rs ys acc : Requests) :
    mergeRev rs ys acc = acc.reverse ++ merge rs ys := by
  induction rs generalizing ys acc with
  | nil => simp [mergeRev,merge]
  | cons r rs ih => cases r <;> simp [mergeRev,merge,ih]

def mergeFast (rs ys : Requests) := mergeRev rs ys []

@[csimp] theorem merge_eq : merge = mergeFast := by
  funext rs ys
  simp [mergeFast,mergeRev_eq]

def Contains (a b : Option Packet) := ∀ p, a = some p → b = some p

theorem contains (rs ys : Requests) : List.Forall₂ Contains rs (merge rs ys) := by
  induction rs generalizing ys with
  | nil => exact .nil
  | cons r rs ih =>
    cases r with
    | none => exact .cons (by simp [Contains]) (ih _)
    | some p => exact .cons (fun _ h => h) (ih _)

theorem merge_perm {rs ys : Requests}
    (count : rs.length = (rs.filterMap id).length + ys.length) :
    (merge rs ys).Perm ((rs.filterMap id).map some ++ ys) := by
  induction rs generalizing ys with
  | nil =>
    have : ys = [] := by simpa using count.symm
    subst ys
    exact .rfl
  | cons r rs ih =>
    cases r with
    | some p =>
      rw [List.filterMap_cons_some (show id (some p) = some p from rfl)] at count
      simp only [List.length_cons] at count
      simp only [merge,List.filterMap_cons,id_eq,List.map_cons,List.cons_append]
      exact (ih (by omega)).cons _
    | none =>
      cases ys with
      | nil =>
        have := List.length_filterMap_le (f := id) (l := rs)
        rw [List.filterMap_cons_none (show id (none : Option Packet) = none from rfl)] at count
        simp only [List.length_cons,List.length_nil] at count
        omega
      | cons y ys =>
        rw [List.filterMap_cons_none (show id (none : Option Packet) = none from rfl)] at count
        simp only [List.length_cons] at count
        exact ((ih (ys := ys) (by omega)).cons y).trans List.perm_middle.symm

def padding (n : Nat) (xs : List Packet) : Requests :=
  xs.map some ++ List.replicate (n-xs.length) none

def fill (xs : List Packet) (rs : Requests) : Requests :=
  merge rs ((leftover xs (rs.filterMap id)).map some ++
    List.replicate (rs.length-xs.length) none)

theorem fill_ok {xs : List Packet} {rs : Requests} (sub : (rs.filterMap id).Sublist xs)
    (count : xs.length ≤ rs.length) :
    List.Forall₂ Contains rs (fill xs rs) ∧ (fill xs rs).Perm (padding rs.length xs) := by
  have good := leftover_perm sub
  have length := good.length_eq
  rw [List.length_append] at length
  refine ⟨contains _ _,(merge_perm ?_).trans ?_⟩
  · rw [List.length_append,List.length_map,List.length_replicate]
    omega
  · rw [← List.append_assoc,← List.map_append,padding]
    exact (good.map some).append_right _

end Uxn.ZK.Proof.Universal.AdjacentAir.ArgumentSlots

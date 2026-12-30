import ZKVM.Transparent.Fetch

/-! Follow the path actually taken, including repeated keys. A different
history can only change this path at a query where lookup differs. -/
namespace Uxn.ZK.Transparent.Expanded
open Proof.Oracles

variable {α : Type} {q : Nat} {t : Client α} {f : Bits → Prop} {g h : Proof.Oracle}

def visits : Client α → Proof.Oracle → List Bits
  | .done _, _ => []
  | .ask k p next, g =>
    let a := g.answer k p
    k :: visits (next a.1) a.2

theorem visit_bound (c : Calls q t) (g : Proof.Oracle) : (visits t g).length ≤ q := by
  induction c generalizing g with
  | done => exact Nat.zero_le _
  | ask _ _ _ ih => exact Nat.succ_le_succ (ih _ _)

def Agree (f : Bits → Prop) (q : Nat) (g h : Proof.Oracle) :=
  (∀ j < q, g.tape j = h.tape j) ∧
    ∀ k, f k → g.table.lookup k = h.table.lookup k

theorem next (ok : Agree f (q+1) g h) (k : Bits) (p : Option Bool) (good : f k) :
    (g.answer k p).1 = (h.answer k p).1 ∧ Agree f q (g.answer k p).2 (h.answer k p).2 := by
  have same := ok.1 0 (by omega)
  simp only [Proof.Oracle.answer,ok.2 _ good,same]
  split
  · exact ⟨rfl,fun j hj => ok.1 j (by omega),ok.2⟩
  · refine ⟨rfl,fun j hj => ok.1 (j+1) (by omega),?_⟩
    intro i hi
    simp only [List.lookup_cons,ok.2 i hi]

theorem follow (c : Calls q t) (ok : Agree f q g h) (good : ∀ k ∈ visits t g, f k) :
    (t.run reference g).1 = (t.run reference h).1 ∧ visits t g = visits t h := by
  induction c generalizing g h with
  | done => exact ⟨rfl,rfl⟩
  | ask k p _ ih =>
    obtain ⟨eq,step⟩ := next ok k p (good _ (List.mem_cons_self ..))
    have rest := ih _ step (fun j mem => good j (List.mem_cons_of_mem k mem))
    simp only [Tree.run,reference,visits,← eq,rest.1,rest.2,and_self]

def candidates (n : Nat) (t : Client α) (g : Proof.Oracle) :=
  (g.table.map Prod.fst ++ visits t g).map (guess n)

theorem candidate_bound (n : Nat) (c : Calls q t) (g : Proof.Oracle) :
    (candidates n t g).length ≤ g.table.length + q := by
  simp only [candidates,List.length_map,List.length_append]
  exact Nat.add_le_add_left (visit_bound c g) _

theorem stable (n : Nat) (c : Calls q t)
    (inputs : ∀ j < q, g.tape j = h.tape j) (prior : g.table = h.table) :
    candidates n t g = candidates n t h := by
  have ok : Agree (fun _ => True) q g h := ⟨inputs,by simp [prior]⟩
  rw [candidates,candidates,prior,(follow c ok (by simp)).2]

theorem absent {n : Nat} {s : Bits} (outside : s ∉ candidates n t g)
    (k : Bits) (matchSeed : guess n k = s) : g.table.lookup k = none := by
  rw [List.lookup_eq_none_iff]
  intro a ha
  rw [bne_iff_ne]
  rintro rfl
  exact outside (List.mem_map.mpr ⟨_,List.mem_append_left _ (List.mem_map.mpr ⟨_,ha,rfl⟩),matchSeed⟩)

theorem untouched {n : Nat} {s : Bits} (outside : s ∉ candidates n t g)
    (c : Calls q t) (inputs : ∀ j < q, g.tape j = h.tape j)
    (prior : ∀ k, guess n k ≠ s → g.table.lookup k = h.table.lookup k) :
    (t.run reference g).1 = (t.run reference h).1 :=
  (follow c (f := fun k => guess n k ≠ s) ⟨inputs,prior⟩ fun k mem eq =>
    outside (List.mem_map.mpr ⟨k,List.mem_append_right _ mem,eq⟩)).1

end Uxn.ZK.Transparent.Expanded

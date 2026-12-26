import ZKVM.Proof.Universal.Arguments

/-! Every reachable argument cell has a unique position in the table.
An ordered sequence of such reads admits a linear merge with the unused
table entries when constructing the permutation witness. -/
namespace Uxn.ZK.Proof.Universal.Arguments

def Before (p q : Packet) := p.index < q.index ∨ p.index = q.index ∧ p.offset < q.offset

theorem ordered (x : PublicInput) : (table x).Pairwise Before := by
  apply List.pairwise_flatten.mpr
  constructor
  · intro block mem
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
    exact List.pairwise_ofFn.mpr fun _ _ less => Or.inr ⟨rfl,less⟩
  · apply List.pairwise_ofFn.mpr
    intro i j ij a ha b hb
    obtain ⟨_,rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨_,rfl⟩ := List.mem_ofFn.mp hb
    exact Or.inl ij

private theorem merge {xs ys : List Packet} (xp : xs.Pairwise Before)
    (yp : ys.Pairwise Before) (sub : xs ⊆ ys) : xs.Sublist ys := by
  induction ys generalizing xs with
  | nil => simp_all
  | cons y ys ih =>
    cases xs with
    | nil => exact List.nil_sublist _
    | cons x xs =>
      obtain ⟨hx,tx⟩ := List.pairwise_cons.mp xp
      obtain ⟨hy,ty⟩ := List.pairwise_cons.mp yp
      by_cases h : x = y
      · subst x
        apply List.Sublist.cons_cons
        apply ih tx ty
        intro p hp
        rcases List.mem_cons.mp (sub (List.mem_cons_of_mem _ hp)) with rfl|hit
        · have := hx _ hp
          unfold Before at this
          omega
        exact hit
      · have hit : x ∈ ys := (List.mem_cons.mp (sub List.mem_cons_self)).resolve_left h
        apply List.Sublist.cons
        apply ih xp ty
        intro p hp
        rcases List.mem_cons.mp (sub hp) with rfl|ok
        · have := hy _ hit
          have := hx _ ((List.mem_cons.mp hp).resolve_left (Ne.symm h))
          unfold Before at *
          omega
        exact ok

theorem sublist {x : PublicInput} {xs : List Packet} (orderedReads : xs.Pairwise Before)
    (found : ∀ p ∈ xs, p ∈ table x) : xs.Sublist (table x) :=
  merge orderedReads (ordered x) (fun {_} => found _)

theorem size (x : PublicInput) : (table x).length ≤ x.steps*x.steps := by
  unfold table
  dsimp only
  rw [List.length_flatten]
  refine le_trans (List.sum_le_card_nsmul _ x.steps ?_) ?_
  · intro n mem
    obtain ⟨block,h,rfl⟩ := List.mem_map.mp mem
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    rw [chunk,List.length_ofFn]
    exact min_le_left _ _
  · rw [List.length_map,List.length_ofFn,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (min_le_left ..)

end Uxn.ZK.Proof.Universal.Arguments

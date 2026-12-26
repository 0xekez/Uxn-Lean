import ZKVM.Proof.Universal.Air

/-! Extract an assignment frozen before the challenge. Correct each
committed column separately, then use only the common support supplied
by scalar FRI to replace the values read by each constraint group. -/
namespace Uxn.ZK.Proof.Universal
open Proximity Polynomial Finset FriSupport
open scoped Classical
variable {A I S K J : Type} [Field K] [Fintype A] [Fintype I]

namespace Domain
variable (d : Domain A I S K)

def code := rs d.publicPoint (2 * Fintype.card A - 1)

theorem dist : Separated d.code (3 * (4 * Fintype.card A)) :=
  rs_separated d.injective (by rw [d.size]; have := d.pos; omega)

theorem decode_word (v : I → K) :
    ∃ p : K[X], p.natDegree < 2 * Fintype.card A ∧
      ∀ i, Interleave.correct d.code (4 * Fintype.card A) v i = p.eval (d.publicPoint i) := by
  obtain ⟨p,low,eq⟩ := Interleave.correct_mem d.code (4 * Fintype.card A) v
  exact ⟨p,by have := d.pos; omega,eq⟩

noncomputable def decode (v : I → K) := (d.decode_word v).choose

noncomputable def extract (v : Mat J I K) : Mat J A K :=
  fun j a => (d.decode (v j)).eval (d.privatePoint a)

theorem same (s : S) {P : I → Prop} (small : (failures P).card ≤ 4 * Fintype.card A)
    {p q : K[X]} (low : p.natDegree < 4 * Fintype.card A) (low' : q.natDegree < 4 * Fintype.card A)
    (eq : ∀ i, P i → P (d.shift s i) → p.eval (d.publicPoint i) = q.eval (d.publicPoint i)) :
    p = q := by
  let good := univ.filter (fun i => P i ∧ P (d.shift s i))
  have few : (failures fun i => P (d.shift s i)).card ≤ (failures P).card := by
    apply card_le_card_of_injOn (d.shift s) _ (d.shift s).injective.injOn
    intro i hit
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hit).2⟩
  have cover : (univ : Finset I) ⊆ good ∪
      (failures P ∪ failures (fun i => P (d.shift s i))) := by
    intro i _
    simp only [good,failures,mem_union,mem_filter,mem_univ,true_and]
    tauto
  have many := (card_le_card cover).trans ((card_union_le ..).trans
    (Nat.add_le_add_left (card_union_le ..) _))
  rw [card_univ,d.size] at many
  apply sub_eq_zero.mp
  refine Constraint.zero_of_nodes (x := fun i : ↥good => d.publicPoint i)
    (d.injective.comp Subtype.val_injective) ?_ ?_
  · rw [Fintype.card_coe]
    exact lt_of_le_of_lt (natDegree_sub_le ..) (by omega)
  · intro i
    obtain ⟨a,b⟩ := (mem_filter.mp i.property).2
    rw [eval_sub,eq _ a b,sub_self]

end Domain

namespace Air
variable {d : Domain A I S K} (g : Air d J)
    {v : Mat (Column J S) I K} {mask : I → K} {w : Column J S → K}
    {z : K} {u : I → K} {P : I → Prop}

/-- The correction for any column uses only that column's commitment.
Neither the auxiliary columns nor the low-degree proof can change it. -/
theorem recover [Fintype J] [Fintype S]
    (safe : Interleave.Safe d.code (4 * Fintype.card A) mask v w)
    (word : u ∈ d.code) (small : (failures P).card ≤ 4 * Fintype.card A)
    (mixed : ∀ i, P i → Interleave.mix mask v w i = u i)
    (checks : ∀ i, P i → ∀ s, g.check z v i s) :
    g.Combined (d.extract (fun j => v (.inl j))) z := by
  have correct := Interleave.recover safe word small mixed
  let p := fun j => d.decode (v j)
  have low (j) : (p j).natDegree < 2 * Fintype.card A := (d.decode_word (v j)).choose_spec.1
  have eq (j i) (h : P i) : v j i = (p j).eval (d.publicPoint i) :=
    (correct j i h).trans ((d.decode_word (v j)).choose_spec.2 i)
  intro s a
  obtain ⟨q,deg,ev⟩ := g.compose z s (fun j => p (.inl j)) (fun _ => low _)
  obtain ⟨Z,_,degZ,hz⟩ := d.vanish
  obtain ⟨L,_,degL,hl⟩ := d.split
  have identity : q = Z * (p (.inr (s,false)) - L * p (.inr (s,true))) := by
    apply d.same s small deg
    · refine lt_of_le_of_lt natDegree_mul_le ?_
      have bound := (natDegree_sub_le (p (.inr (s,false))) (L * p (.inr (s,true)))).trans
        (max_le_max (le_refl _) natDegree_mul_le)
      have := low (.inr (s,false))
      have := low (.inr (s,true))
      omega
    · intro i hi hs
      have left : (fun j : J => v (.inl j) i) =
          fun j => (p (.inl j)).eval (d.publicPoint i) := funext fun _ => eq _ _ hi
      have right : (fun j : J => v (.inl j) (d.shift s i)) =
          fun j => (p (.inl j)).eval (d.publicPoint i + d.offset s) := by
        rw [← d.onGrid]
        exact funext fun _ => eq _ _ hs
      have ok := checks i hi s
      rw [check,left,right,ev,hz,hl,eq _ _ hi,eq _ _ hi] at ok
      simpa only [eval_mul,eval_sub] using ok
  unfold values Domain.extract
  rw [d.onSource]
  change fold z (g.run s _ (fun j => (p (.inl j)).eval _) (fun j => (p (.inl j)).eval _)) = _
  rw [ev,identity,eval_mul,← hz,d.roots,zero_mul]

end Air
end Uxn.ZK.Proof.Universal

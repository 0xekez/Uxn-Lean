import ZKVM.Proof.Universal.Mix
import ZKVM.Proof.Universal.Batch
import ZKVM.Proof.Constraint.Interpolation

/-! All constraints involving the same translation share a quotient.
At a sampled index the verifier reads the current row and its translated
neighbours. Every group needs only two rows, even when the number of
columns, gates or distinct translations increases. -/
namespace Uxn.ZK.Proof.Universal
open Proximity Polynomial

structure Grid (A I S K : Type) where
  privatePoint : A → K
  publicPoint : I → K
  injective : Function.Injective publicPoint
  distinct : Function.Injective privatePoint
  offset : S → K
  source : S → A → A
  shift : S → Equiv.Perm I

variable {A I S K J : Type} [Field K] [Fintype A] [Fintype I]

structure Domain (A I S K : Type) [Field K] [Fintype A] [Fintype I] extends Grid A I S K where
  pos : 0 < Fintype.card A
  size : Fintype.card I = 16 * Fintype.card A
  onSource : ∀ s a, privatePoint (source s a) = privatePoint a + offset s
  onGrid : ∀ s i, publicPoint (shift s i) = publicPoint i + offset s
  zero : K → K
  splitter : K → K
  roots : ∀ a, zero (privatePoint a) = 0
  vanish : ∃ p : K[X], p.Monic ∧ p.natDegree = Fintype.card A ∧ ∀ x, zero x = p.eval x
  split : ∃ p : K[X], p.Monic ∧ p.natDegree = Fintype.card A ∧ ∀ x, splitter x = p.eval x

abbrev Mat (J I K : Type) := J → I → K

/-- Application-specific residuals. Polynomial interpretation and
degree are obligations of each gadget. The pointwise evaluator is the
only part called at verification time. -/
structure Air (d : Domain A I S K) (J : Type) where
  run : S → K → (J → K) → (J → K) → List K
  count : Nat
  bounded : ∀ s x l r, (run s x l r).length ≤ count
  degree : ∀ s (p : J → K[X]), (∀ j, (p j).natDegree < 2 * Fintype.card A) →
    ∃ ps : List K[X], (∀ q ∈ ps, q.natDegree < 4 * Fintype.card A) ∧
      ∀ x, run s x (fun j => (p j).eval x) (fun j => (p j).eval (x + d.offset s)) =
        ps.map (fun q => q.eval x)

namespace Air
variable {d : Domain A I S K} (g : Air d J)

abbrev Column (J S : Type) := J ⊕ S × Bool

def values (v : Mat J A K) (s : S) (a : A) :=
  g.run s (d.privatePoint a) (fun j => v j a) (fun j => v j (d.source s a))

def Valid (v : Mat J A K) := ∀ s a, ∀ x ∈ g.values v s a, x = 0

def Combined (v : Mat J A K) (z : K) := ∀ s a, fold z (g.values v s a) = 0

theorem combine {v : Mat J A K} (ok : g.Valid v) (z : K) : g.Combined v z :=
  fun s a => fold_zero _ (ok s a)

/-- A single nonzero residual at a single private row suffices. The
exception bound has no multiplicative factor for rows or translations. -/
theorem exceptions (v : Mat J A K) :
    ∃ bad : Finset K, bad.card ≤ g.count ∧ ∀ z ∉ bad, g.Combined v z → g.Valid v := by
  by_cases yes : g.Valid v
  · exact ⟨∅,by simp,fun _ _ _ => yes⟩
  unfold Valid at yes
  push Not at yes
  obtain ⟨s,a,x,mem,ne⟩ := yes
  let rows := g.values v s a
  let cs := rows.map fun y (_ : Unit) => y
  obtain ⟨bad,small,hit⟩ := composition_law K cs
    ⟨fun _ => x,List.mem_map.mpr ⟨x,mem,rfl⟩,(),ne⟩
  refine ⟨bad,small.le.trans ?_,?_⟩
  · rw [show cs.length = rows.length from List.length_map _]
    exact g.bounded ..
  · intro z out check
    apply False.elim ∘ out ∘ hit z
    intro i
    simpa [cs,Function.comp_def,rows] using check s a

def check (z : K) (v : Mat (Column J S) I K) (i : I) (s : S) : Prop :=
  fold z (g.run s (d.publicPoint i) (fun j => v (.inl j) i)
    (fun j => v (.inl j) (d.shift s i))) =
    d.zero (d.publicPoint i) *
      (v (.inr (s,false)) i - d.splitter (d.publicPoint i) * v (.inr (s,true)) i)

private theorem fold_poly {m : Nat} (z : K) (xs : List K[X]) (pos : 0 < m)
    (small : ∀ p ∈ xs, p.natDegree < m) :
    ∃ p : K[X], p.natDegree < m ∧ ∀ x, p.eval x = fold z (xs.map (fun q => q.eval x)) := by
  induction xs with
  | nil => exact ⟨0,by simpa using pos,fun _ => by simp [fold]⟩
  | cons p xs ih =>
    obtain ⟨q,low,eq⟩ := ih (fun y mem => small _ (List.mem_cons_of_mem _ mem))
    refine ⟨p + C z * q,lt_of_le_of_lt (natDegree_add_le ..)
      (max_lt (small _ (List.mem_cons_self ..)) (lt_of_le_of_lt (natDegree_C_mul_le ..) low)),?_⟩
    intro x
    rw [eval_add,eval_mul,eval_C,eq,List.map_cons,fold]

theorem compose (z : K) (s : S) (p : J → K[X])
    (low : ∀ j, (p j).natDegree < 2 * Fintype.card A) :
    ∃ q : K[X], q.natDegree < 4 * Fintype.card A ∧
      ∀ x, fold z (g.run s x (fun j => (p j).eval x)
        (fun j => (p j).eval (x + d.offset s))) = q.eval x := by
  obtain ⟨ps,small,ev⟩ := g.degree s p low
  obtain ⟨q,bound,eq⟩ := fold_poly z ps (by have := d.pos; omega) small
  exact ⟨q,bound,fun x => by rw [ev,eq]⟩

end Air
end Uxn.ZK.Proof.Universal

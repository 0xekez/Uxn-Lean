import ZKVM.Proof.Universal.Air

/-! Zero-copy wiring and parallel composition on the same domain.
For an opening the checker merely selects columns and concatenates the
lists of residuals. Only the global batching count changes. -/
namespace Uxn.ZK.Proof.Universal.Air
open Polynomial
variable {A I S K J L : Type} [Field K] [Fintype A] [Fintype I]
  {d : Domain A I S K}

def rewire (v : Air d J) (w : J → L) : Air d L where
  run i x r t := v.run i x (r ∘ w) (t ∘ w)
  count := v.count
  bounded _ _ _ _ := v.bounded _ _ _ _
  degree i p low := v.degree i (p ∘ w) (fun _ => low _)

theorem rewire_valid (v : Air d J) (w : J → L) (m : Mat L A K) :
    (v.rewire w).Valid m ↔ v.Valid (m ∘ w) := Iff.rfl

@[simp] theorem rewire_count (v : Air d J) (w : J → L) : (v.rewire w).count = v.count := rfl

def append (u v : Air d J) : Air d J where
  run i x r t := u.run i x r t ++ v.run i x r t
  count := u.count + v.count
  bounded i x r t := by
    rw [List.length_append]
    exact Nat.add_le_add (u.bounded i x r t) (v.bounded i x r t)
  degree i p low := by
    obtain ⟨a,ha,ea⟩ := u.degree i p low
    obtain ⟨b,hb,eb⟩ := v.degree i p low
    exact ⟨a ++ b,List.forall_mem_append.mpr ⟨ha,hb⟩,fun x => by rw [ea,eb,List.map_append]⟩

theorem append_valid (u v : Air d J) (m : Mat J A K) :
    (u.append v).Valid m ↔ u.Valid m ∧ v.Valid m := by
  simp only [Valid,values,append,List.forall_mem_append,forall_and]

@[simp] theorem append_count (u v : Air d J) : (u.append v).count = u.count + v.count := rfl

end Uxn.ZK.Proof.Universal.Air

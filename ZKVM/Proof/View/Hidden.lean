import ZKVM.Proof.View.Packets

/-!
Remove undisclosed leaf entries from the comparison oracle. Tracking
a set of allowed differences is enough to control the observer, even
when some of its queries repeat earlier ones.
-/
namespace Uxn.ZK.Proof.View
open RO Merkle

variable {P : Bits → Prop} {g h : Oracle}

/-- Every bounded read has a list of keys that suffices for its
actual run on the given oracle. This list can depend on all answers
received during the run. -/
theorem consulted {α : Type} {m : Nat} {f : Read α} (bound : Reads m f) (h : Oracle) :
    ∃ keys : List Bits, keys.length ≤ m ∧ ∀ (P : Bits → Prop) (g : Oracle),
      Agree P g h → (∀ k ∈ keys, ¬ P (frameOf k)) → (f g).1 = (f h).1 := by
  induction bound generalizing h with
  | result => exact ⟨[],Nat.zero_le _,fun _ _ _ _ => rfl⟩
  | @query m k next _ ih =>
    obtain ⟨ks,len,ok⟩ := ih (bit k h).1 (bit k h).2
    refine ⟨k::ks,Nat.succ_le_succ len,?_⟩
    intro P g agree avoid
    obtain ⟨eq,after⟩ := agree.bit k (avoid k (.head _))
    rw [run_bind,run_bind,eq]
    exact ok P _ after fun x mem => avoid x (.tail _ mem)

variable {n id j p : Nat} {u v : Index j → Option Bits}

def ExceptLeaves (P : Bits → Prop) (n id : Nat) (u v : Index j → Option Bits) :=
  ∀ i, u i = v i ∨
    (∀ x, u i = some x → P (Merkle.frame n id (.leaf x))) ∧
    (∀ x, v i = some x → P (Merkle.frame n id (.leaf x)))

private theorem missed {x : Option Bits} {k : Bits} (d : Bits) (out : ¬ P (frameOf k))
    (hidden : ∀ z, x = some z → P (Merkle.frame n id (.leaf z))) :
    (match x with
     | none => ([] : History)
     | some z => store (Merkle.frame n id (.leaf z)) 0 d).lookup k = none := by
  cases x with
  | none => rfl
  | some z =>
    change (store _ _ _).lookup _ = _
    cases eq : (store (Merkle.frame n id (.leaf z)) 0 d).lookup k with
    | none => rfl
    | some b =>
      obtain ⟨l,r,split,_⟩ := List.lookup_eq_some_iff.mp eq
      have mem : (k,b) ∈ store (Merkle.frame n id (.leaf z)) 0 d := by
        rw [split]; simp
      exact (out ((store_frame mem).symm ▸ hidden _ rfl)).elim

theorem lookup_records (d : Nat → Bits) (p : Nat) (same : ExceptLeaves P n id u v)
    (k : Bits) (out : ¬ P (frameOf k)) :
    (records n id d j p u).lookup k = (records n id d j p v).lookup k := by
  induction j generalizing p with
  | zero =>
    rw [records,records]
    rcases same Fin.elim0 with eq | ⟨x,y⟩
    · rw [eq]
    · exact (missed _ out x).trans (missed _ out y).symm
  | succ j ih =>
    rw [records,records,List.lookup_append,List.lookup_append,List.lookup_append,List.lookup_append]
    have side (b : Bool) :
        ExceptLeaves P n id (fun i => u (Fin.cons b i)) (fun i => v (Fin.cons b i)) :=
      fun i => same _
    rw [ih _ (side true),ih _ (side false)]

end Uxn.ZK.Proof.View

import ZKVM.Proof.RO.Trials
import ZKVM.Proof.RO.Keys

/-!
Identify a request by removing the self-delimiting index. Malformed
keys are allowed to activate a frame early. This only increases the
number of trials that have to be counted.
-/
namespace Uxn.ZK.Proof.RO

def frameOf (k : Bits) : Bits := ((k.drop 32).dropWhile id).tail

private theorem drop_length (n : Nat) (s : Bits) : ((Code.bits n ++ s).dropWhile id).tail = s := by
  change ((List.replicate n true ++ [false] ++ s).dropWhile id).tail = s
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ]; exact ih

theorem frameOf_key (s : Bits) (i : Nat) : frameOf (key s i) = s := by
  have len : (Code.wordBits (BitVec.ofNat 32 i)).length = 32 := by simp [Code.wordBits]
  unfold frameOf key compact
  rw [List.append_assoc,List.drop_left' len,drop_length]

def frames (t : History) := t.map (fun p => frameOf p.1)

theorem recorded {s : Bits} {i : Nat} {b : Bool} {t : History}
    (hit : t.lookup (key s i) = some b) : s ∈ frames t := by
  induction t with
  | nil => contradiction
  | cons p t ih =>
    obtain ⟨k,v⟩ := p
    simp only [List.lookup] at hit
    split at hit
    · next eq =>
      have same := beq_iff_eq.mp eq
      subst k
      exact List.mem_cons.mpr (.inl (frameOf_key _ _).symm)
    · exact List.mem_cons.mpr (.inr (ih hit))

theorem untouched {s : Bits} {t : History} (h : s ∉ frames t) (i : Nat) :
    t.lookup (key s i) = none := by
  cases found : t.lookup (key s i) with
  | none => rfl
  | some => exact (h (recorded found)).elim

theorem coordinate (k : Bits) : ∃ j : Nat, ∀ i, i ≠ j → ∀ s, key s i ≠ k := by
  by_cases parsed : ∃ i s, key s i = k
  · obtain ⟨j,s,rfl⟩ := parsed
    exact ⟨j,fun _ ne _ h => ne (key_injective h).1⟩
  · exact ⟨0,fun i _ s h => parsed ⟨i,s,h⟩⟩

end Uxn.ZK.Proof.RO

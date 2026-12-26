import ZKVM.Proof.RO.Replies

/-!
Cuts in the actual history. The oldest query for a frame determines
a canonical cut that can be used even by an out-of-order protocol.
-/
namespace Uxn.ZK.Proof.RO

def Cut (s : Bits) (t g : History) :=
  ∃ k b, frameOf k = s ∧ (k,b)::t <:+ g

variable {s : Bits} {t u g : History}

theorem Cut.past (p : Cut s t g) : t <:+ g := by
  obtain ⟨k,b,_,old⟩ := p
  exact (List.suffix_cons (k,b) t).trans old

theorem Cut.extend (p : Cut s t u) (old : u <:+ g) : Cut s t g := by
  obtain ⟨k,b,eq,h⟩ := p
  exact ⟨k,b,eq,h.trans old⟩

theorem first_cut (seen : s ∈ frames g) : Cut s (Replies.before s g) g := by
  induction g with
  | nil => contradiction
  | cons p t ih =>
    obtain ⟨k,b⟩ := p
    rw [Replies.before]
    split
    · next old => exact (ih old).extend (List.suffix_cons _ _)
    · next new => exact ⟨k,b,((List.mem_cons.mp seen).resolve_right new).symm,⟨[],rfl⟩⟩

theorem Trials.registered_mono {α : Type} {start : History → Bits → List α}
    (old : t <:+ g) : Trials.registered start t ⊆ Trials.registered start g := by
  obtain ⟨xs,rfl⟩ := old
  induction xs with
  | nil => exact fun _ hit => hit
  | cons p xs ih =>
    obtain ⟨k,b⟩ := p
    rw [List.cons_append,Trials.registered]
    exact fun _ hit => List.mem_append_right _ (ih hit)

end Uxn.ZK.Proof.RO

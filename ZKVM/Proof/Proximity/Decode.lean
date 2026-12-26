import ZKVM.Proof.Proximity.Amplify
import ZKVM.Proof.Protocol.Rule

namespace Uxn.ZK.Proof.Proximity

def InjectsAt {A : Type} (l : Nat) (read : Bits → A) :=
  ∀ ⦃d e⦄, d.length = l → e.length = l → read d = read e → d = e

/-- Pull back a finite error list along an injection. This is a
counting argument only, independent of the verifier implementation. -/
theorem pullback {A : Type} {l : Nat} {read : Bits → A} (inj : InjectsAt l read) (bad : Finset A) :
    ∃ xs : List Bits, xs.length ≤ bad.card ∧
      ∀ d : Bits, d.length = l → read d ∈ bad → d ∈ xs := by
  classical
  let pre (a : A) := if h : ∃ d, d.length = l ∧ read d = a then h.choose else []
  refine ⟨bad.toList.map pre,by simp,?_⟩
  intro d hd hit
  refine List.mem_map.mpr ⟨_,Finset.mem_toList.mpr hit,?_⟩
  unfold pre
  split
  · next ok => exact inj ok.choose_spec.1 hd ok.choose_spec.2
  · next no => exact (no ⟨d,hd,rfl⟩).elim

end Uxn.ZK.Proof.Proximity

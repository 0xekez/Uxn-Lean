import ZKVM.Proof.Protocol.Interactive
import ZKVM.Proof.Proximity.Schedule

/-! A lookup in a list of valid answers agrees with the committed row. -/
namespace Uxn.ZK.Proof.Proximity
open Protocol RO

def requestAt {l : Nat} (pos : Nat) (i : Merkle.Index l) (a : Answer) :=
  a.position == pos && List.ofFn a.index == List.ofFn i

def lookup {l : Nat} (as : List Answer) (pos : Nat) (i : Merkle.Index l) :=
  (as.find? (requestAt pos i)).map Answer.data

variable {l : Nat} {es : List Entry} {as : List Answer} {d : Bits}
    {pos : Nat} {i : Merkle.Index l}

theorem authenticated (valid : ∀ a ∈ as, Answer.Valid es a) (got : lookup as pos i = some d) :
    ∃ e, es[pos]? = some e ∧ e.rows i = d := by
  obtain ⟨a,hit,rfl⟩ := Option.map_eq_some_iff.mp got
  obtain ⟨e,atIndex,agrees⟩ := valid a (List.mem_of_find?_eq_some hit)
  have ok := List.find?_some hit
  simp only [requestAt,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨rfl,eq⟩ := ok
  have size := congrArg List.length eq
  simp only [List.length_ofFn] at size
  subst l
  obtain rfl := List.ofFn_injective eq
  exact ⟨e,atIndex,agrees⟩

structure Address where
  position : Nat
  height : Nat
  index : Merkle.Index height

def address {b : Nat} (j : Nat) (i : Position b j) : Address := ⟨j,j+(b+3),i⟩

end Uxn.ZK.Proof.Proximity

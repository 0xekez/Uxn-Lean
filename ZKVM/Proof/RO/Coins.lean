import ZKVM.Properties
import ZKVM.Proof.History

/-!
Read-only access to the specification's lazy random oracle. A read may
extend the history. Repeating a sequence of adaptive reads against any
extension of that history returns the same values and consumes no tape.
-/
namespace Uxn.ZK.Proof.RO

abbrev Read := StateM Oracle

def Extends (h g : Oracle) :=
  ∀ k b, h.table.lookup k = some b → g.table.lookup k = some b

theorem Extends.refl (h : Oracle) : Extends h h := fun _ _ e => e

theorem Extends.trans {h g j : Oracle} (hg : Extends h g) (gj : Extends g j) :
    Extends h j := fun k b e => gj k b (hg k b e)

def Stable (f : Read α) : Prop :=
  ∀ h, Extends h (f h).2 ∧
    ∀ g, Extends (f h).2 g → f g = ((f h).1,g)

theorem Stable.pure (a : α) : Stable (pure a) :=
  fun h => ⟨Extends.refl h, fun _ _ => rfl⟩

theorem Stable.bind {f : Read α} {g : α → Read β}
    (hf : Stable f) (hg : ∀ a, Stable (g a)) : Stable (f >>= g) := by
  intro h
  obtain ⟨first,read⟩ := hf h
  obtain ⟨second,replay⟩ := hg (f h).1 (f h).2
  refine ⟨first.trans second,fun t ext => ?_⟩
  change g (f t).1 (f t).2 = _
  rw [read t (second.trans ext)]
  exact replay t ext

def bit (key : Bits) : Read Bool := fun h => h.answer key none

theorem bit_stable (key : Bits) : Stable (bit key) := by
  intro h
  have saved : (bit key h).2.table.lookup key = some (bit key h).1 := by
    simp only [bit,Oracle.answer]
    cases eq : h.table.lookup key <;> simp [eq]
  constructor
  · intro k b old
    simp only [bit,Oracle.answer]
    cases hit : h.table.lookup key with
    | some => exact old
    | none =>
      have ne : key ≠ k := fun eq => by subst k; simp [hit] at old
      simp [List.lookup, beq_eq_false_iff_ne.mpr (Ne.symm ne),old]
  · intro g ext
    exact (show g.answer key none = _ from by
      unfold Oracle.answer
      rw [ext _ _ saved])

/-- Low bits first, so distinct bit positions usually differ immediately.
The quotient is included too. No two natural indices share this encoding. -/
def compact (i : Nat) : Bits :=
  Code.wordBits (BitVec.ofNat 32 i) ++ Code.bits (i / 2^32)

def key (frame : Bits) (i : Nat) : Bits := compact i ++ frame

end Uxn.ZK.Proof.RO

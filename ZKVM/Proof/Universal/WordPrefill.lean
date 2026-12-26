import ZKVM.Proof.Universal.WordReader

/-! Cache a bounded mask prefix on the caller thread before the
workers read their respective columns. The limit concerns storage
only. Longer inputs use the same bit-exact scheduled reader. -/
namespace Uxn.ZK.Proof
namespace Executable.Timing

/-- Materialize the aligned prefix before dispatching columns. Calling a
shared higher-order tape from several workers otherwise requires the
same reference counter to be updated at every single bit. -/
@[noinline] def WordTape.prefill (a : WordTape) (count : Nat) : WordTape :=
  let data := Vector.ofFn fun i : Fin count => a.atWord (i.val*64)
  let get := fun j : Nat =>
    if h : j/64 < count ∧ j/64*64 = j then data[j/64] else a.atWord j
  ⟨a.atBit,get,by
    intro j
    dsimp only [get,data]
    split
    · rename_i h
      rw [Vector.getElem_ofFn,h.2,a.correct]
    · exact a.correct j⟩

end Executable.Timing

namespace Universal.Circuit
open Geometry Executable.Timing

/-- A 64-bit process uses a pointer and a boxed UInt64 per entry,
about 96 MiB at this limit, excluding allocator overhead. -/
def cacheMasks (count width : Nat) : Bool := width == 64 && decide (count ≤ 2^22)

@[noinline] def prefilled (n c h k l s : Nat) (a : WordTape) : Randomness c h k l s :=
  let count := (k+l+s+2)*2^h
  scheduled n c h k l s (if cacheMasks count (FieldAt c h).width then a.prefill count else a)

theorem prefilled_eq (n c h k l s : Nat) (a : WordTape) :
    prefilled n c h k l s a = direct n c h k l s a.atBit := by
  unfold prefilled
  dsimp only
  split <;> rw [scheduled_eq]
  rfl

end Universal.Circuit
end Uxn.ZK.Proof

import ZKVM.Proof.Universal.Scale.EntropyWord
import ZKVM.Proof.Executable.Input

/-! Place the packed seed bits at the ticks where the prover reads them.
The logical extension of the tape is used only in proofs. -/
namespace Uxn.ZK.Proof.Universal.Scale

private theorem injective (i : Executable.Request) : Function.Injective i.position := by
  intro j k eq
  let d := max j k
  have fit : d < (i.blocks d).count := calc
    d < 2^d := Nat.lt_two_pow_self
    _ ≤ (Executable.Request.clock.scale i+2)^d := Nat.pow_le_pow_left (by omega) d
    _ ≤ Executable.Request.clock.span i * (Executable.Request.clock.scale i+2)^d :=
      Nat.le_mul_of_pos_left _ (Executable.Request.clock.positive i)
    _ ≤ (i.blocks d).count := i.enough d
  exact congrArg Fin.val (i.distinct d
    (a₁ := ⟨j,(le_max_left ..).trans_lt fit⟩)
    (a₂ := ⟨k,(le_max_right ..).trans_lt fit⟩) eq)

noncomputable def inflate (i : Executable.Request) (r : Coins) : Coins :=
  Function.extend i.position r (fun _ => false)

theorem inflate_eq (i : Executable.Request) (r : Coins) :
    inflate i r ∘ i.position = r := by
  funext j
  exact (injective i).extend_apply r (fun _ => false) j

end Uxn.ZK.Proof.Universal.Scale

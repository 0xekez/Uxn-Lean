import ZKVM.Properties.Encoding

/-! Correct decoding of the receipt returned by the clocked prover. -/
namespace Uxn.ZK

open Code (bits decode)

theorem Code.decode_bits {α : Type} [Code α] (inj : Function.Injective (bits (α := α))) (x : α) :
    decode α (some (bits x)) = some x := by
  have encoded : ∃ y : α, bits y = bits x := ⟨x, rfl⟩
  rw [decode, dif_pos encoded, inj encoded.choose_spec]

theorem decode_receipt (r : Receipt) : decode Receipt (some (bits r)) = some r :=
  Code.decode_bits receipt_bits_injective r

theorem decode_receipt_eq (msg : Option Bits) : decode Receipt msg = msg.bind readReceipt := by
  cases msg with
  | none => rfl
  | some bs =>
    simp only [decode, Option.bind_some]
    split
    · next h => exact (readReceipt_bits h.choose).symm.trans (congrArg readReceipt h.choose_spec)
    · next h =>
      cases e : readReceipt bs with
      | none => rfl
      | some r => exact (h ⟨r, readReceipt_sound e⟩).elim

end Uxn.ZK

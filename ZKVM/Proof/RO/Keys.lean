import ZKVM.Proof.RO.Coins

/-! The compact encoding separates the bit position from the rest
of the oracle key without assuming digest injectivity. -/
namespace Uxn.ZK.Proof.RO
open private readWord_bits length_delimited from ZKVM.Properties.Encoding

theorem key_injective {s t : Bits} {i j : Nat} (same : key s i = key t j) :
    i = j ∧ s = t := by
  have eq := congrArg (Receipt.readWord 32).run same
  simp only [key,compact,List.append_assoc,readWord_bits,Option.some.injEq,Prod.mk.injEq,
    BitVec.toNat_ofNat] at eq
  obtain ⟨hi,rest⟩ := length_delimited eq.2
  have lo : i % 2^32 = j % 2^32 := eq.1
  exact ⟨by omega,rest⟩

end Uxn.ZK.Proof.RO

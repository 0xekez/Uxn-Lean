import ZKVM.Proof.Universal.Cpu.Transition
import ZKVM.Proof.Universal.Memory

/-! Exact recovery of a valid bus transaction from a physical row.
The length conditions rule out truncating another, longer transaction. -/
namespace Uxn.ZK.Proof.Universal.Cpu
open Air Proximity
variable {R : Type} [Field R]

private theorem addr_injective : Function.Injective (fun a : Loc => BitVec.ofNat 17 a.code) := by
  have h (a : Loc) : a.code < 2^17 := by
    cases a <;> simp only [Loc.code] <;> omega
  intro x y e
  have eq := congrArg BitVec.toNat e
  simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (h _)] at eq
  exact Loc.code_injective eq

theorem Slot.encode_injective : Function.Injective (encode R) := by
  rintro (_|⟨a,b,c⟩) (_|⟨x,y,z⟩) <;> simp [encode,bits_injective.eq_iff,
    show ∀ x y : Loc, BitVec.ofNat 17 x.code = BitVec.ofNat 17 y.code ↔ x=y from
      fun _ _ => addr_injective.eq_iff]

theorem Registers.encode_injective : Function.Injective (encode R) := by
  rintro ⟨a,b,c,d,(_|e),g⟩ ⟨u,v,w,x,(_|y),z⟩ <;>
    simp [encode,bits_injective.eq_iff,liftBit]

end Uxn.ZK.Proof.Universal.Cpu

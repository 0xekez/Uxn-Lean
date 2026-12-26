import ZKVM.Proof.Universal.Wide.Native

/-! Read a narrow scalar directly from the natural-number representation
of a field element. This skips a full conversion on every butterfly. -/
namespace Uxn.ZK.Proof.Universal.Wide.W512
open Proximity.Binary.Packed

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

theorem bits_embed (x : UInt64) : (embed x).bits.toNat = x.toNat := by
  simp only [embed,bits,high,low,W256.bits,W256.high,W256.low,W128.bits,W128.high,
    W128.low,BitVec.toNat_append]
  simp

def factor (x : BitVec 512) (y : W512) : W512 :=
  if x.toNat < 2^64 then short x.toNat.toUInt64 y else (ofBits x).mul y

theorem factor_eq (x : BitVec 512) (y : W512) :
    (factor x y).bits = (ops 9).mul x y.bits := by
  unfold factor
  split
  · rename_i h
    refine (short_eq _ _).trans ?_
    refine congrArg (fun z => (ops 9).mul z y.bits) ?_
    apply BitVec.eq_of_toNat_eq
    rw [bits_embed]
    exact Nat.mod_eq_of_lt h
  · exact (mul_eq _ _).trans (congrArg (fun z => (ops 9).mul z y.bits) (bits_ofBits x))

end Uxn.ZK.Proof.Universal.Wide.W512

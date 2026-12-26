import ZKVM.Proof.Universal.Wide.Word

/-! Perform each extraction with one machine conversion and one shift.
Constructing intermediate BitVecs would pay for repeated reductions
modulo powers of two. -/
namespace Uxn.ZK.Proof.Universal.Wide.W512

private theorem split {k a b c d : Nat} {x : BitVec k} (bound : c + d ≤ b) :
    (x.extractLsb' a b).extractLsb' c d = x.extractLsb' (a+c) d := by
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  simp only [BitVec.getLsbD_extractLsb',h,decide_true,Bool.true_and]
  simp [show c + i < b by omega, Nat.add_assoc]

def unpack (x : BitVec 512) : W512 :=
  let n := x.toNat
  ⟨n.toUInt64, (n >>> 64).toUInt64, (n >>> 128).toUInt64, (n >>> 192).toUInt64,
    (n >>> 256).toUInt64, (n >>> 320).toUInt64, (n >>> 384).toUInt64, (n >>> 448).toUInt64⟩

@[csimp] theorem unpack_eq : ofBits = unpack := by
  funext x
  simp only [ofBits,W128.ofBits,W256.ofBits,join,W256.join,W128.join]
  simp only [split (show 0 + 128 ≤ 256 by decide),split (show 128 + 128 ≤ 256 by decide),
    split (show 0 + 64 ≤ 128 by decide),split (show 64 + 64 ≤ 128 by decide)]
  rfl

private def combine (x : W512) : Nat :=
  let a := (x.x1.toNat <<< 64) ||| x.x0.toNat
  let b := (x.x3.toNat <<< 64) ||| x.x2.toNat
  let c := (x.x5.toNat <<< 64) ||| x.x4.toNat
  let d := (x.x7.toNat <<< 64) ||| x.x6.toNat
  (((d <<< 128) ||| c) <<< 256) ||| ((b <<< 128) ||| a)

private theorem combine_eq (x : W512) : combine x = x.bits.toNat := by
  simp only [bits,high,low,W256.bits,W256.high,W256.low,W128.bits,W128.high,W128.low,
    BitVec.toNat_append]
  rfl

def pack (x : W512) : BitVec 512 := ⟨⟨combine x, by rw [combine_eq]; exact x.bits.isLt⟩⟩

@[csimp] theorem pack_eq : bits = pack := by
  funext x
  exact BitVec.eq_of_toNat_eq (combine_eq x).symm

end Uxn.ZK.Proof.Universal.Wide.W512

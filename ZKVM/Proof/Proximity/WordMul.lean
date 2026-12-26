import ZKVM.Proof.Proximity.Packed

/-! Short multipliers in the binary tower. A multiplier drawn from a
smaller subfield acts on each coordinate independently. Test the actual
word, so this remains an exact multiplication for any pair of inputs. -/
namespace Uxn.ZK.Proof.Proximity.Binary.Packed.Word

private theorem narrow {f : Binary} {a : Ops f.width} (ok : Correct f a)
    (x : BitVec f.width) (y : BitVec (f.width+f.width)) :
    (double a).mul ((0 : BitVec f.width) ++ x) y =
      a.mul x (hi y) ++ a.mul x (lo y) := by
  have zero : decode f 0 = 0 := by
    have e := xor f 0 0
    erw [BitVec.xor_zero] at e
    exact (add_left_cancel ((add_zero _).trans e)).symm
  apply (decode f.double).injective
  refine (ok.double.mul _ _).trans ?_
  rw [join f,split f y,join f,zero]
  rw [ok.mul x (hi y),ok.mul x (lo y)]
  change (⟨decode f x,0⟩ : f.Double) * ⟨_,_⟩ = _
  apply QuadraticAlgebra.ext <;>
    simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,zero_mul,mul_zero,add_zero]

@[inline] private def low32 (x : UInt16) (y : UInt32) : UInt32 :=
  join32 (m16 x (y >>> 16).toUInt16) (m16 x y.toUInt16)

private theorem low32_eq (x : UInt16) (y : UInt32) :
    low32 x y = m32 (join32 0 x) y := by
  apply UInt32.toBitVec_inj.mp
  simp only [low32,join32_eq,m32_eq,m16_eq]
  exact (narrow (correct 4) x.toBitVec y.toBitVec).symm

@[inline] private def low64 (x : UInt16) (y : UInt64) : UInt64 :=
  join64 (low32 x (y >>> 32).toUInt32) (low32 x y.toUInt32)

private theorem low64_eq (x : UInt16) (y : UInt64) :
    low64 x y = m64 (join64 0 (join32 0 x)) y := by
  apply UInt64.toBitVec_inj.mp
  simp only [low64,low32_eq,m32_eq,join64_eq,m64_eq]
  exact (narrow (correct 5) (join32 0 x).toBitVec y.toBitVec).symm

@[inline] def product (x y : UInt64) : UInt64 :=
  if x = join64 0 (join32 0 x.toUInt16) then low64 x.toUInt16 y else m64 x y

theorem product_eq (x y : UInt64) : product x y = m64 x y := by
  unfold product
  split
  · rename_i h
    rw [low64_eq,← h]
  · rfl

end Uxn.ZK.Proof.Proximity.Binary.Packed.Word

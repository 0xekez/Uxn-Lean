import ZKVM.Proof.Proximity.WordBits

set_option maxRecDepth 4096
set_option maxHeartbeats 600000
/-! At each quadratic extension, conjugate the input and multiply both
coordinates by the inverse norm in the preceding field. Use native word
products for each step down to the cached inverse of a byte. -/
namespace Uxn.ZK.Proof.Proximity.Binary.Packed.Word

private def reciprocals : Vector UInt8 256 :=
  Vector.ofFn fun i => UInt8.ofBitVec ((cached 3).inv (UInt8.ofNat i.val).toBitVec)

@[inline] private def inverse8 (x : UInt8) : UInt8 := reciprocals[x.toNat]'x.toNat_lt

private theorem inverse8_eq (x : UInt8) :
    (inverse8 x).toBitVec = (ops 3).inv x.toBitVec := by
  simp only [inverse8,reciprocals,Vector.getElem_ofFn,UInt8.ofNat_toNat,ops_cached]
  rfl

private def inverse16 (x : UInt16) : UInt16 :=
  let a := x.toUInt8
  let b := (x >>> 8).toUInt8
  let u := a ^^^ b
  let t := inverse8 (m8 a u ^^^ s8 (m8 b b))
  join16 (m8 t b) (m8 t u)

private theorem inverse16_eq (x : UInt16) :
    (inverse16 x).toBitVec = (ops 4).inv x.toBitVec := by
  simp only [inverse16,join16_eq,m8_eq,inverse8_eq,UInt8.toBitVec_xor,s8_eq]
  rfl

private def inverse32 (x : UInt32) : UInt32 :=
  let a := x.toUInt16
  let b := (x >>> 16).toUInt16
  let u := a ^^^ b
  let t := inverse16 (m16 a u ^^^ s16 (m16 b b))
  join32 (m16 t b) (m16 t u)

private theorem inverse32_eq (x : UInt32) :
    (inverse32 x).toBitVec = (ops 5).inv x.toBitVec := by
  simp only [inverse32,join32_eq,m16_eq,inverse16_eq,UInt16.toBitVec_xor,s16_eq]
  rfl

def inverse64 (x : UInt64) : UInt64 :=
  let a := x.toUInt32
  let b := (x >>> 32).toUInt32
  let u := a ^^^ b
  let t := inverse32 (m32 a u ^^^ s32 (m32 b b))
  join64 (m32 t b) (m32 t u)

theorem inverse64_eq (x : UInt64) : (inverse64 x).toBitVec = (ops 6).inv x.toBitVec := by
  simp only [inverse64,join64_eq,m32_eq,inverse32_eq,UInt32.toBitVec_xor,s32_eq]
  rfl

private def nativeOps : Ops (tower 6).width :=
  { op6 with inv := fun x => (inverse64 (.ofBitVec x)).toBitVec }

private theorem nativeOps_eq : nativeOps = ops 6 := by
  have inv : nativeOps.inv = (ops 6).inv := by
    funext x
    exact inverse64_eq (.ofBitVec x)
  change Ops.mk op6.mul op6.scale nativeOps.inv = _
  rw [inv,op6_eq]

private theorem nativeCorrect : Correct (tower 6) nativeOps := by
  rw [nativeOps_eq]
  exact correct 6

def native (i : Nat) : Binary :=
  if i = 6 then binary nativeCorrect else binary (correct i)

theorem native_eq (i : Nat) : native i = binary (correct i) := by
  unfold native
  split
  · subst i
    exact congrArg (fun a : {a // Correct (tower 6) a} => binary a.property)
      (Subtype.ext nativeOps_eq : (⟨nativeOps, nativeCorrect⟩ : {a // Correct (tower 6) a}) =
        ⟨ops 6,correct 6⟩)
  · rfl

end Uxn.ZK.Proof.Proximity.Binary.Packed.Word

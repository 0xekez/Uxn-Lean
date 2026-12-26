import ZKVM.Proof.Proximity.WordMul
import ZKVM.Proof.Proximity.WordInverse

/-! Byte products in a 64 KiB dense array. The index is a machine word
formed by concatenating the two operands. The table and the scale table
are generated from the original tower arithmetic. -/
namespace Uxn.ZK.Proof.Universal.Wide
open Proximity.Binary.Packed
open Proximity.Binary.Packed.Word

private def products : ByteArray :=
  ⟨Array.ofFn fun i : Fin 65536 => m8 (.ofNat (i.val / 256)) (.ofNat (i.val % 256))⟩

private def scales : ByteArray :=
  ⟨Array.ofFn fun i : Fin 256 => s8 (.ofNat i.val)⟩

@[inline] def byte (x y : UInt8) : UInt8 :=
  products.uget (join16 x y).toUSize (by
    simp only [products,ByteArray.size,Array.size_ofFn,UInt16.toNat_toUSize]
    exact UInt16.toNat_lt _)

@[inline] def scale8 (x : UInt8) : UInt8 :=
  scales.uget x.toUSize (by
    simp only [scales,ByteArray.size,Array.size_ofFn,UInt8.toNat_toUSize]
    exact x.toNat_lt)

theorem byte_eq (x y : UInt8) : byte x y = m8 x y := by
  have j : (join16 x y).toNat = x.toNat * 256 + y.toNat := by
    change (join16 x y).toBitVec.toNat = _
    rw [join16_eq,BitVec.toNat_append]
    rw [← Nat.shiftLeft_add_eq_or_of_lt y.toBitVec.isLt,Nat.shiftLeft_eq]
    rfl
  have := y.toNat_lt
  simp [byte,products,ByteArray.uget,j,show (x.toNat * 256 + y.toNat) / 256 = x.toNat by omega,
    show (x.toNat * 256 + y.toNat) % 256 = y.toNat by omega]

theorem scale8_eq (x : UInt8) : scale8 x = s8 x := by
  simp [scale8,scales,ByteArray.uget]

@[inline] def prod16 (x y : UInt16) : UInt16 :=
  let a := x.toUInt8
  let b := (x >>> 8).toUInt8
  let c := y.toUInt8
  let d := (y >>> 8).toUInt8
  let p := byte a c
  let q := byte b d
  let r := byte (a ^^^ b) (c ^^^ d)
  join16 (r ^^^ p) (p ^^^ scale8 q)

@[inline] def scale16 (x : UInt16) : UInt16 :=
  let a := x.toUInt8
  let b := (x >>> 8).toUInt8
  join16 (scale8 (a ^^^ b)) (scale8 (scale8 b))

theorem prod16_eq (x y : UInt16) : prod16 x y = m16 x y := by
  simp only [prod16,byte_eq,scale8_eq,m16]

theorem scale16_eq (x : UInt16) : scale16 x = s16 x := by
  simp only [scale16,scale8_eq,s16]

@[inline] def prod32 (x y : UInt32) : UInt32 :=
  let a := x.toUInt16
  let b := (x >>> 16).toUInt16
  let c := y.toUInt16
  let d := (y >>> 16).toUInt16
  let p := prod16 a c
  let q := prod16 b d
  let r := prod16 (a ^^^ b) (c ^^^ d)
  join32 (r ^^^ p) (p ^^^ scale16 q)

@[inline] def scale32 (x : UInt32) : UInt32 :=
  let a := x.toUInt16
  let b := (x >>> 16).toUInt16
  join32 (scale16 (a ^^^ b)) (scale16 (scale16 b))

theorem prod32_eq (x y : UInt32) : prod32 x y = m32 x y := by
  simp only [prod32,prod16_eq,scale16_eq,m32]

theorem scale32_eq (x : UInt32) : scale32 x = s32 x := by
  simp only [scale32,scale16_eq,s32]

def prod64 (x y : UInt64) : UInt64 :=
  let a := x.toUInt32
  let b := (x >>> 32).toUInt32
  let c := y.toUInt32
  let d := (y >>> 32).toUInt32
  let p := prod32 a c
  let q := prod32 b d
  let r := prod32 (a ^^^ b) (c ^^^ d)
  join64 (r ^^^ p) (p ^^^ scale32 q)

def scale64 (x : UInt64) : UInt64 :=
  let a := x.toUInt32
  let b := (x >>> 32).toUInt32
  join64 (scale32 (a ^^^ b)) (scale32 (scale32 b))

theorem prod64_eq (x y : UInt64) : prod64 x y = m64 x y := by
  simp only [prod64,prod32_eq,scale32_eq,m64]

theorem scale64_eq (x : UInt64) : scale64 x = s64 x := by
  simp only [scale64,scale32_eq,s64]

end Uxn.ZK.Proof.Universal.Wide

import ZKVM.Proof.Universal.Wide.Lookup

/-! Flat native lanes at the top three levels of the tower. Concatenation
and splitting have matching bit order, so the tower equations also prove
all three native arithmetic operations by structural rewriting. -/
namespace Uxn.ZK.Proof.Universal.Wide
open Proximity.Binary Proximity.Binary.Packed Proximity.Binary.Packed.Word

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

private theorem low_join {w : Nat} (a b : BitVec w) : lo (b ++ a) = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i lt
  simp [lo,BitVec.getLsbD_append,lt]

private theorem high_join {w : Nat} (a b : BitVec w) : hi (b ++ a) = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i lt
  rw [hi,BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_append]
  simp [lt]

private theorem mul_join {w : Nat} (o : Ops w) (a b c d : BitVec w) :
    (Packed.double o).mul (b ++ a) (d ++ c) =
      (o.mul (a ^^^ b) (c ^^^ d) ^^^ o.mul a c) ++ (o.mul a c ^^^ o.scale (o.mul b d)) := by
  simp only [Packed.double,low_join,high_join]

private theorem scale_join {w : Nat} (o : Ops w) (a b : BitVec w) :
    (Packed.double o).scale (b ++ a) = o.scale (a ^^^ b) ++ o.scale (o.scale b) := by
  simp only [Packed.double,low_join,high_join]

private theorem inv_join {w : Nat} (o : Ops w) (a b : BitVec w) :
    (Packed.double o).inv (b ++ a) =
      let u := a ^^^ b
      let t := o.inv (o.mul a u ^^^ o.scale (o.mul b b))
      o.mul t b ++ o.mul t u := by
  simp only [Packed.double,low_join,high_join]

structure W128 where
  x0 : UInt64
  x1 : UInt64

namespace W128

@[inline] def low (x : W128) : UInt64 := x.x0
@[inline] def high (x : W128) : UInt64 := x.x1
@[inline] def join (b a : UInt64) : W128 := ⟨a,b⟩

def bits (x : W128) : BitVec 128 := x.high.toBitVec ++ x.low.toBitVec

def ofBits (x : BitVec 128) : W128 :=
  join (.ofBitVec (x.extractLsb' 64 64)) (.ofBitVec (x.extractLsb' 0 64))

theorem bits_join (a b : UInt64) : (join b a).bits = b.toBitVec ++ a.toBitVec := rfl

theorem bits_ofBits (x : BitVec 128) : (ofBits x).bits = x := by
  rw [ofBits,bits_join,UInt64.toBitVec_ofBitVec,UInt64.toBitVec_ofBitVec]
  exact BitVec.extractLsb'_append_extractLsb' (w := 64) (len := 64)

@[inline] def xor (x y : W128) : W128 :=
  ⟨x.x0 ^^^ y.x0, x.x1 ^^^ y.x1⟩

theorem xor_eq (x y : W128) : (x.xor y).bits = x.bits ^^^ y.bits := by
  change (join (x.high ^^^ y.high) (x.low ^^^ y.low)).bits = _
  rw [bits_join,UInt64.toBitVec_xor,UInt64.toBitVec_xor,bits,bits,BitVec.xor_append]

def scale (x : W128) : W128 :=
  join (scale64 (x.low ^^^ x.high)) (scale64 (scale64 x.high))

theorem scale_eq (x : W128) : x.scale.bits = (ops 7).scale x.bits := by
  refine Eq.trans ?_ (scale_join (ops 6) x.low.toBitVec x.high.toBitVec).symm
  simp only [scale,bits_join,scale64_eq,s64_eq,UInt64.toBitVec_xor]
  rfl

def full (x y : W128) : W128 :=
  let p := prod64 x.low y.low
  let q := prod64 x.high y.high
  let r := prod64 (x.low ^^^ x.high) (y.low ^^^ y.high)
  join (r ^^^ p) (p ^^^ (scale64 q))

theorem full_eq (x y : W128) : (x.full y).bits = (ops 7).mul x.bits y.bits := by
  refine Eq.trans ?_ (mul_join (ops 6) x.low.toBitVec x.high.toBitVec y.low.toBitVec y.high.toBitVec).symm
  simp only [full,bits_join,prod64_eq,m64_eq,scale64_eq,s64_eq,UInt64.toBitVec_xor]
  rfl

def inv (x : W128) : W128 :=
  let u := (x.low ^^^ x.high)
  let t := inverse64 ((prod64 x.low u) ^^^ (scale64 (prod64 x.high x.high)))
  join (prod64 t x.high) (prod64 t u)

theorem inv_eq (x : W128) : x.inv.bits = (ops 7).inv x.bits := by
  refine Eq.trans ?_ (inv_join (ops 6) x.low.toBitVec x.high.toBitVec).symm
  simp only [inv,bits_join,prod64_eq,m64_eq,scale64_eq,s64_eq,UInt64.toBitVec_xor,inverse64_eq]
  rfl

end W128

structure W256 where
  x0 : UInt64
  x1 : UInt64
  x2 : UInt64
  x3 : UInt64

namespace W256

@[inline] def low (x : W256) : W128 := ⟨x.x0,x.x1⟩
@[inline] def high (x : W256) : W128 := ⟨x.x2,x.x3⟩
@[inline] def join (b a : W128) : W256 := ⟨a.x0,a.x1,b.x0,b.x1⟩

def bits (x : W256) : BitVec 256 := x.high.bits ++ x.low.bits

def ofBits (x : BitVec 256) : W256 :=
  join (.ofBits (x.extractLsb' 128 128)) (.ofBits (x.extractLsb' 0 128))

theorem bits_join (a b : W128) : (join b a).bits = b.bits ++ a.bits := rfl

theorem bits_ofBits (x : BitVec 256) : (ofBits x).bits = x := by
  rw [ofBits,bits_join,W128.bits_ofBits,W128.bits_ofBits]
  exact BitVec.extractLsb'_append_extractLsb' (w := 128) (len := 128)

@[inline] def xor (x y : W256) : W256 :=
  ⟨x.x0 ^^^ y.x0, x.x1 ^^^ y.x1, x.x2 ^^^ y.x2, x.x3 ^^^ y.x3⟩

theorem xor_eq (x y : W256) : (x.xor y).bits = x.bits ^^^ y.bits := by
  change (join (x.high.xor y.high) (x.low.xor y.low)).bits = _
  rw [bits_join,W128.xor_eq,W128.xor_eq,bits,bits,BitVec.xor_append]

def scale (x : W256) : W256 :=
  join (W128.scale (x.low.xor x.high)) (W128.scale (W128.scale x.high))

theorem scale_eq (x : W256) : x.scale.bits = (ops 8).scale x.bits := by
  refine Eq.trans ?_ (scale_join (ops 7) x.low.bits x.high.bits).symm
  simp only [scale,bits_join,W128.scale_eq,W128.xor_eq]
  rfl

def full (x y : W256) : W256 :=
  let p := W128.full x.low y.low
  let q := W128.full x.high y.high
  let r := W128.full (x.low.xor x.high) (y.low.xor y.high)
  join (r.xor p) (p.xor (W128.scale q))

theorem full_eq (x y : W256) : (x.full y).bits = (ops 8).mul x.bits y.bits := by
  refine Eq.trans ?_ (mul_join (ops 7) x.low.bits x.high.bits y.low.bits y.high.bits).symm
  simp only [full,bits_join,W128.full_eq,W128.scale_eq,W128.xor_eq]
  rfl

def inv (x : W256) : W256 :=
  let u := (x.low.xor x.high)
  let t := W128.inv ((W128.full x.low u).xor (W128.scale (W128.full x.high x.high)))
  join (W128.full t x.high) (W128.full t u)

theorem inv_eq (x : W256) : x.inv.bits = (ops 8).inv x.bits := by
  refine Eq.trans ?_ (inv_join (ops 7) x.low.bits x.high.bits).symm
  simp only [inv,bits_join,W128.full_eq,W128.scale_eq,W128.xor_eq,W128.inv_eq]
  rfl

end W256

structure W512 where
  x0 : UInt64
  x1 : UInt64
  x2 : UInt64
  x3 : UInt64
  x4 : UInt64
  x5 : UInt64
  x6 : UInt64
  x7 : UInt64

namespace W512

@[inline] def low (x : W512) : W256 := ⟨x.x0,x.x1,x.x2,x.x3⟩
@[inline] def high (x : W512) : W256 := ⟨x.x4,x.x5,x.x6,x.x7⟩
@[inline] def join (b a : W256) : W512 := ⟨a.x0,a.x1,a.x2,a.x3,b.x0,b.x1,b.x2,b.x3⟩

def bits (x : W512) : BitVec 512 := x.high.bits ++ x.low.bits

def ofBits (x : BitVec 512) : W512 :=
  join (.ofBits (x.extractLsb' 256 256)) (.ofBits (x.extractLsb' 0 256))

theorem bits_join (a b : W256) : (join b a).bits = b.bits ++ a.bits := rfl

theorem bits_ofBits (x : BitVec 512) : (ofBits x).bits = x := by
  rw [ofBits,bits_join,W256.bits_ofBits,W256.bits_ofBits]
  exact BitVec.extractLsb'_append_extractLsb' (w := 256) (len := 256)

@[inline] def xor (x y : W512) : W512 :=
  ⟨x.x0 ^^^ y.x0, x.x1 ^^^ y.x1, x.x2 ^^^ y.x2, x.x3 ^^^ y.x3, x.x4 ^^^ y.x4, x.x5 ^^^ y.x5, x.x6 ^^^ y.x6, x.x7 ^^^ y.x7⟩

theorem xor_eq (x y : W512) : (x.xor y).bits = x.bits ^^^ y.bits := by
  change (join (x.high.xor y.high) (x.low.xor y.low)).bits = _
  rw [bits_join,W256.xor_eq,W256.xor_eq,bits,bits,BitVec.xor_append]

def scale (x : W512) : W512 :=
  join (W256.scale (x.low.xor x.high)) (W256.scale (W256.scale x.high))

theorem scale_eq (x : W512) : x.scale.bits = (ops 9).scale x.bits := by
  refine Eq.trans ?_ (scale_join (ops 8) x.low.bits x.high.bits).symm
  simp only [scale,bits_join,W256.scale_eq,W256.xor_eq]
  rfl

def full (x y : W512) : W512 :=
  let p := W256.full x.low y.low
  let q := W256.full x.high y.high
  let r := W256.full (x.low.xor x.high) (y.low.xor y.high)
  join (r.xor p) (p.xor (W256.scale q))

theorem full_eq (x y : W512) : (x.full y).bits = (ops 9).mul x.bits y.bits := by
  refine Eq.trans ?_ (mul_join (ops 8) x.low.bits x.high.bits y.low.bits y.high.bits).symm
  simp only [full,bits_join,W256.full_eq,W256.scale_eq,W256.xor_eq]
  rfl

def inv (x : W512) : W512 :=
  let u := (x.low.xor x.high)
  let t := W256.inv ((W256.full x.low u).xor (W256.scale (W256.full x.high x.high)))
  join (W256.full t x.high) (W256.full t u)

theorem inv_eq (x : W512) : x.inv.bits = (ops 9).inv x.bits := by
  refine Eq.trans ?_ (inv_join (ops 8) x.low.bits x.high.bits).symm
  simp only [inv,bits_join,W256.full_eq,W256.scale_eq,W256.xor_eq,W256.inv_eq]
  rfl

end W512

end Uxn.ZK.Proof.Universal.Wide

import ZKVM.Transparent.Entropy

/-! A full field mask consumes exactly the first eight lanes of one
SHAKE256 block. Read the words before squeezing bytes. This avoids a
round trip through a byte array and a large natural number in the
input to the native forward transform. -/
namespace Uxn.ZK.Transparent.Draw
open Proof.Seed
open Proof.Universal.Wide
open Proof.Universal (Scale.tape)
open private Shake.State Shake.lane Shake.byte Shake.Context.state Shake.Context.tail
  Shake.absorbBlock Shake.squeeze from ZKVM.Proof.Seed.Shake
open private Proof.Seed.block from ZKVM.Proof.Seed.Family
open private Proof.Universal.Scale.byte Proof.Universal.Scale.lanes_bit
  Proof.Universal.Scale.lanes Proof.Universal.Scale.lanes_lt from ZKVM.Proof.Universal.Scale.EntropyWord
open private Expanded.bytes Expanded.prepare from ZKVM.Transparent.Blocks

variable (s : Shake.State)

private theorem emitted (n : Nat) (out : ByteArray) (lt : out.size+n ≤ 136)
    (ok : ∀ i < out.size, Proof.Universal.Scale.byte out i = Shake.byte s i) :
    ∀ i < out.size+n,
      Proof.Universal.Scale.byte (Shake.squeeze n s out.size out) i = Shake.byte s i := by
  induction n generalizing out with
  | zero => exact ok
  | succ n ih =>
    rw [Shake.squeeze,if_neg (show out.size ≠ 136 by omega)]
    have h : (out.push (Shake.byte s out.size)).size = out.size+1 := ByteArray.size_push ..
    rw [← h,show out.size+(n+1) = (out.push (Shake.byte s out.size)).size+n by omega]
    apply ih _ (by omega)
    intro i hi
    rw [Proof.Universal.Scale.byte,dif_pos hi]
    by_cases small : i < out.size
    · specialize ok i small
      rw [Proof.Universal.Scale.byte,dif_pos small] at ok
      exact (Array.getElem_push_lt (xs := out.data) (x := Shake.byte s out.size) small).trans ok
    · have eq : i = out.size := by omega
      subst i
      exact Array.getElem_push_eq

private def bytes := Shake.squeeze 64 s 0 (.emptyWithCapacity 64)

private theorem byte_eq (i : Nat) (lt : i < 64) :
    Proof.Universal.Scale.byte (bytes s) i = Shake.byte s i :=
  emitted s 64 (.emptyWithCapacity 64) (by decide) (by intro i hi; exact False.elim (Nat.not_lt_zero _ hi)) i lt

private theorem lane_eq (i : Nat) (lt : i < 8) :
    ((Proof.Universal.Scale.lanes (bytes s) 0 8 >>> (64*i)).toUInt64) = Shake.lane s i := by
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases small : j < 64
  · change ((_ >>> _)%2^64).testBit j = _
    rw [Nat.testBit_mod_two_pow,decide_eq_true small,Bool.true_and,Nat.testBit_shiftRight,
      Proof.Universal.Scale.lanes_bit _ _ _ _ (by omega),Nat.mul_zero,zero_add,Proof.Universal.Scale.tape,byte_eq s _ (by omega),
      Shake.byte,UInt64.toNat_toUInt8,Nat.testBit_mod_two_pow,decide_eq_true (Nat.mod_lt _ (by decide : 0 < 8)),
      Bool.true_and,UInt64.toNat_shiftRight,Nat.testBit_shiftRight,UInt64.toNat_mul,
      UInt64.toNat_ofNat,UInt64.toNat_ofNat']
    rw [show (64*i+j)/8/8 = i by omega]
    norm_num
    congr 1
    omega
  · have clear (x : UInt64) : x.toNat.testBit j = false :=
      Nat.testBit_lt_two_pow (x.toNat_lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [clear,clear]

private def word : W512 :=
  ⟨Shake.lane s 0,Shake.lane s 1,Shake.lane s 2,Shake.lane s 3,
   Shake.lane s 4,Shake.lane s 5,Shake.lane s 6,Shake.lane s 7⟩

private def extract (ctx : Shake.Context) (j : Nat) : W512 :=
  let a := Shake.update ctx j.toUInt8
  let b := Shake.update a (j >>> 8).toUInt8
  let c := Shake.update b (j >>> 16).toUInt8
  let q := Shake.update c (j >>> 24).toUInt8
  word (Shake.absorbBlock (Shake.Context.state q) (Shake.Context.tail q))

private def decode (b : ByteArray) : W512 :=
  let x := Proof.Universal.Scale.lanes b 0 8
  ⟨x.toUInt64,(x >>> 64).toUInt64,(x >>> 128).toUInt64,(x >>> 192).toUInt64,
    (x >>> 256).toUInt64,(x >>> 320).toUInt64,(x >>> 384).toUInt64,(x >>> 448).toUInt64⟩

private theorem decoded : word s = decode (bytes s) := by
  unfold word
  rw [← lane_eq s 0 (by decide),← lane_eq s 1 (by decide),← lane_eq s 2 (by decide),
    ← lane_eq s 3 (by decide),← lane_eq s 4 (by decide),← lane_eq s 5 (by decide),
    ← lane_eq s 6 (by decide),← lane_eq s 7 (by decide)]
  rfl

theorem extract_eq (ctx : Shake.Context) (j : Nat) :
    extract ctx j = decode (Proof.Seed.block ctx j) := by
  exact decoded _

variable (d : Nat) (t : Bits) (ctx : Expanded.Page d t) (j : Nat)

@[noinline] def load : W512 :=
  if j/2^23 = ctx.number then extract ctx.state (j%2^23)
  else extract (Expanded.prepare d t (j/2^23)) (j%2^23)

theorem load_eq : load d t ctx j = decode (Expanded.load d t ctx j) := by
  simp only [load,Expanded.load,Expanded.bytes,extract_eq]
  split <;> rfl

open Proof.Universal.Geometry
open Proof.Universal.Transform
open Proof.Universal
open private WideColumn.Column WideColumn.Column.one WideColumn.Column.pair
  WideColumn.read WideColumn.write WideColumn.write_read from ZKVM.Proof.Universal.Wide.Transform
open private Expanded.scalar from ZKVM.Transparent.Entropy

variable {m : Nat}

private def fill : {m : Nat} → Tree W512 m → WideColumn.Column m
  | _, .one x => WideColumn.Column.one x
  | _, .pair a b => WideColumn.Column.pair (fill a) (fill b)

private theorem fill_eq (x : Tree W512 m) (i : Proof.Proximity.VectorBits m) :
    (WideColumn.write (fill x)).get i = (x.get i).bits := by
  induction x with
  | one => rfl
  | pair _ _ l r =>
    simp only [fill,WideColumn.write,Proof.Additive.Table.get]
    cases i 0 <;> simp only [Bool.false_eq_true,if_true,if_false,l,r] <;> rfl

def column (h : Nat) :=
  let start := j*2^h
  let p := Expanded.page d t start
  fill (Coset.fill (d := h) fun i => load d t p (start+i.val))

set_option exponentiation.threshold 512 in
private theorem widen (c h : Nat) (w : (FieldAt c h).width = 512) (b : ByteArray) :
    (decode b).bits.setWidth (FieldAt c h).width = Scale.scalar c h b 0 := by
  let x := BitVec.ofNat 512 (Proof.Universal.Scale.lanes b 0 8)
  have lossless : (decode b).bits.toNat = Proof.Universal.Scale.lanes b 0 8 := by
    have lt : Proof.Universal.Scale.lanes b 0 8 < 2^512 := Proof.Universal.Scale.lanes_lt ..
    have eq : x.toNat = Proof.Universal.Scale.lanes b 0 8 := Nat.mod_eq_of_lt lt
    have lanes : decode b = W512.unpack x := by rw [W512.unpack,eq]; rfl
    rw [lanes,← W512.unpack_eq,W512.bits_ofBits,eq]
  apply BitVec.eq_of_toNat_eq
  have lt : Proof.Universal.Scale.lanes b 0 8 < 2^(FieldAt c h).width := by
    rw [w]; exact Proof.Universal.Scale.lanes_lt b 0 8
  rw [BitVec.toNat_setWidth,lossless,Nat.mod_eq_of_lt lt]
  unfold Scale.scalar
  erw [dif_pos (show (FieldAt c h).width % 64 = 0 by rw [w])]
  change _ = Proof.Universal.Scale.lanes b (0*(8*((FieldAt c h).width/64))) ((FieldAt c h).width/64)
  rw [w]

theorem column_eq (c h : Nat) (w : (FieldAt c h).width = 512)
    (i : Row h) :
    ((WideColumn.write (column d t j h)).get i).setWidth (FieldAt c h).width =
      (Expanded.column d t c h j).get i := by
  obtain ⟨u,rfl⟩ := (Adjacent.order h).surjective i
  unfold column Expanded.column
  erw [fill_eq,Coset.fill_get _ u,Coset.fill_get _ u]
  rw [load_eq,Expanded.scalar,if_pos w]
  exact widen c h w _

end Uxn.ZK.Transparent.Draw

import ZKVM.Proof.Seed.Shake
import ZKVM.Proof.Seed.Blocks

/-! SHAKE256 evaluation of public oracle frames. Batching shares a 512-bit
output block and preserves every individual bit request. -/
namespace Uxn.ZK.Proof.Seed

private structure Packed where
  state : Shake.Context
  value : UInt8 := 0
  used : UInt8 := 0

@[inline] private def pack (p : Packed) (b : Bool) : Packed :=
  let value := p.value ||| (b.toUInt8 <<< p.used)
  if p.used = 7 then {state := Shake.update p.state value}
  else ⟨p.state,value,p.used+1⟩

/-- Little-endian bit packing followed by a single one and zero fill.
The highest set bit of the final byte marks the exact end of the data. -/
private def padBits (p : Packed) : Shake.Context :=
  Shake.update p.state (p.value ||| (1 <<< p.used))

private def tagged (s : Shake.Context) (tag : UInt8) (data : Bits) : Shake.Context :=
  padBits (data.foldl pack {state := Shake.update s tag})

/-- The last four bytes are a fixed-width little-endian block number.
The first 32 bits of a long key select a block and one of its 512 bits. -/
private def block (s : Shake.Context) (j : Nat) : ByteArray :=
  let s := Shake.update s j.toUInt8
  let s := Shake.update s (j >>> 8).toUInt8
  let s := Shake.update s (j >>> 16).toUInt8
  Shake.finish (Shake.update s (j >>> 24).toUInt8) 64

private def select (bytes : ByteArray) (i : Nat) : Bool :=
  ((bytes[i % 512 / 8]?.getD 0 >>> (i % 8).toUInt8) &&& 1) != 0

private def index (low : Bits) := (BitVec.ofBoolListLE low).toNat

private def answer (s : Shake.Context) (key : Bits) : Bool :=
  let low := key.take 32
  if low.length = 32 then
    let i := index low
    select (block (tagged s 1 (key.drop 32)) (i / 512)) i
  else select (Shake.finish (tagged s 0 key) 1) 0

/-- Every index below 2^32 has the same high quotient code, a single
false bit. Absorb it and the whole frame once, then hash one counter
per 512 output bits. Larger lengths use the unrestricted bit definition. -/
private def batch (s : Shake.Context) (n : Nat) (frame : Bits) : Bits :=
  if n ≤ 2^32 then
    let context := tagged s 1 (false :: frame)
    let data := Vector.ofFn fun j : Fin ((n+511)/512) => block context j.val
    List.ofFn fun i : Fin n => select (data.get ⟨i.val / 512,by omega⟩) i.val
  else digest (answer s) n frame

private theorem decode_word (i : Nat) (lt : i < 2^32) :
    index (Code.wordBits (BitVec.ofNat 32 i)) = i := by
  unfold index
  let w := BitVec.ofNat 32 i
  have len : (Code.wordBits w).length = 32 := by simp [Code.wordBits]
  have eq : (BitVec.ofBoolListLE (Code.wordBits w)).cast len = w := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD]
    simp [Code.wordBits,hj]
  rw [← BitVec.toNat_cast len,eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt]

private theorem answer_index (s : Shake.Context) (frame : Bits) (i : Nat) (lt : i < 2^32) :
    answer s (RO.key frame i) = select (block (tagged s 1 (false :: frame)) (i / 512)) i := by
  have len : (Code.wordBits (BitVec.ofNat 32 i)).length = 32 := by simp [Code.wordBits]
  simp only [answer,RO.key,RO.compact,List.append_assoc,List.take_left' len,
    List.drop_left' len,len,if_true,decode_word i lt,Nat.div_eq_of_lt lt]
  rfl

private theorem get_ofFn {n : Nat} (f : Fin n → ByteArray) (i : Fin n) :
    (Vector.ofFn f).get i = f i := Vector.getElem_ofFn i.isLt

private theorem batch_correct (s : Shake.Context) (n : Nat) (frame : Bits) :
    batch s n frame = digest (answer s) n frame := by
  unfold batch
  split
  next le =>
    unfold digest
    apply congrArg List.ofFn
    funext i
    simp only [get_ofFn,answer_index s frame _ (i.isLt.trans_le le)]
  next => rfl

private theorem extract_index (i : Nat) :
    index (Code.wordBits (BitVec.ofNat 32 i)) = i % 2^32 := by
  have word : BitVec.ofNat 32 i = BitVec.ofNat 32 (i % 2^32) := by
    apply BitVec.eq_of_toNat_eq
    simp
  rw [word]
  exact decode_word _ (Nat.mod_lt _ (by decide))

end Uxn.ZK.Proof.Seed

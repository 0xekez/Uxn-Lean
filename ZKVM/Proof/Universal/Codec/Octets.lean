import ZKVM.Proof.Universal.Codec.Cursor

/-! For a large opened row, extract the unaligned edges bitwise and
use a 256-byte alphabet for all full octets in between. -/
namespace Uxn.ZK.Proof.Universal.Codec.Cursor
namespace Octets

private structure Eight where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  e : Bool
  f : Bool
  g : Bool
  h : Bool

private def bits (n : Nat) : Eight :=
  ⟨n.testBit 0,n.testBit 1,n.testBit 2,n.testBit 3,
    n.testBit 4,n.testBit 5,n.testBit 6,n.testBit 7⟩

private def alphabet : Vector Eight 256 := Vector.ofFn fun i => bits i.val

@[inline] private def prepend (b : UInt8) (tail : Bits) : Bits :=
  let x := alphabet[b.toNat]'b.toNat_lt
  x.a :: x.b :: x.c :: x.d :: x.e :: x.f :: x.g :: x.h :: tail

private theorem prepend_eq (b : UInt8) (tail : Bits) :
    prepend b tail = List.ofFn (fun j : Fin 8 => b.toNat.testBit j.val) ++ tail := by
  simp only [prepend,alphabet,Vector.getElem_ofFn,bits]
  rfl

private def get (buf : ByteArray) (j : Nat) : UInt8 :=
  if lt : j < buf.size then buf[j] else 0

private theorem octet_eq (buf : ByteArray) (j : Nat) (tail : Bits) :
    prepend (get buf j) tail = slice ⟨buf,8*j⟩ 8 ++ tail := by
  rw [prepend_eq,slice]
  apply congrArg (· ++ tail)
  apply congrArg List.ofFn
  funext i
  have div : (8*j+i.val)/8 = j := by omega
  have rem : (8*j+i.val)%8 = i.val := by omega
  simp only [bit,div,rem,get]
  split
  · rfl
  · exact Nat.zero_testBit _

private theorem slice_add (w : Cursor) (n m : Nat) :
    w.slice (n+m) = w.slice n ++ (w.skip n).slice m := by
  simp only [slice,List.ofFn_add,bit,Fin.val_castLE,Fin.val_natAdd,skip,Nat.add_assoc]

private def fill (buf : ByteArray) (start : Nat) : Nat → Bits → Bits
  | 0, tail => tail
  | n+1, tail => fill buf start n (prepend (get buf (start+n)) tail)

private theorem fill_eq (buf : ByteArray) (start n : Nat) (tail : Bits) :
    fill buf start n tail = slice ⟨buf,8*start⟩ (8*n) ++ tail := by
  induction n generalizing tail with
  | zero => simp [fill,slice]
  | succ n ih =>
    rw [fill,ih,octet_eq,Nat.mul_succ,slice_add,List.append_assoc,Nat.mul_add]
    rfl

private def edge (w : Cursor) (n : Nat) : Bits := List.ofFn (fun i : Fin n => w.bit i.val)

def extract (w : Cursor) (n : Nat) : Bits :=
  let first := (8-w.pos%8)%8
  if first ≤ n then
    let count := (n-first)/8
    let last := (n-first)%8
    let tail := edge (w.skip (first+8*count)) last
    edge w first ++ fill w.bytes ((w.pos+first)/8) count tail
  else edge w n

theorem extract_eq (w : Cursor) (n : Nat) : extract w n = w.slice n := by
  let first := (8-w.pos%8)%8
  let count := (n-first)/8
  let last := (n-first)%8
  have pos : 8*((w.pos+first)/8) = w.pos+first := by unfold first; omega
  dsimp only [extract]
  split
  · next le =>
    have len : first + (8*count+last) = n := by unfold count last first; omega
    rw [fill_eq,pos]
    have eq := slice_add w first (8*count+last)
    rw [len,slice_add (w.skip first),skip_skip] at eq
    exact eq.symm
  · rfl

end Octets

@[csimp] theorem slice_fast : slice = Octets.extract :=
  funext fun w => funext fun n => (Octets.extract_eq w n).symm

end Uxn.ZK.Proof.Universal.Codec.Cursor

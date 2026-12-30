import ZKVM.Transparent.Tree

/-! Dense storage for small Merkle subtrees. Both children use a
fixed-width digest and a payload whose length depends only on height.
Only the top of the tree needs a closure at each fork. -/
namespace Uxn.ZK.Transparent.Compact
open Proof.RO.Merkle (Index Path)
open Proof.RO
open Proof.Universal hiding store
open Proof.Seed (Blocks)
open private store read read_store branch walk walk_eq from ZKVM.Transparent.Tree

namespace Heap
variable (H : Blocks) (n id : Nat) {d : Nat}

private def width (n : Nat) := (n+7)/8

private def length (n : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => let k := width n + length n d; k+k

private def cut (k : Nat) (xs : ByteArray) := (xs.extract 0 k,xs.extract k xs.size)

private theorem cut_eq (k : Nat) (a b : ByteArray) (ok : a.size = k) :
    cut k (a ++ b) = (a,b) := by
  subst k
  have tail : (a ++ b).extract a.size (a ++ b).size = b := by
    apply ByteArray.ext
    rw [ByteArray.data_extract,ByteArray.data_append,ByteArray.size_append]
    change ((a.data ++ b.data).extract a.data.size (a.data.size + b.data.size)) = _
    rw [Array.extract_append_right]
    simp
  have head : (a ++ b).extract 0 a.size = a := by
    rw [ByteArray.extract_append]
    simp
  exact Prod.ext head tail

private def decode (n : Nat) : (h : Nat) → ByteArray → Index h → Bits → Path h
  | 0, _, _, row => .leaf row
  | h+1, bs, i, row =>
    let both := cut (width n + length n h) bs
    let left := cut (width n) both.1
    let right := cut (width n) both.2
    let j := fun k => i k.succ
    if i 0 then .next (decode n h right.2 j row) (read (n,left.1))
    else .next (decode n h left.2 j row) (read (n,right.1))

private structure Segment (n d : Nat) where
  digest : ByteArray
  bytes : ByteArray
  size : bytes.size = length n d

variable (a b : Segment n d)

private def materialize : Nodes d := ⟨a.digest,decode n d a.bytes⟩

private theorem size (x : Bits) (ok : x.length = n) : (store x).2.size = width n := by
  simp [store,ByteArray.size,ok,width]

private def join (x y : Bits) (hx : x.length = n) (hy : y.length = n) : Segment n (d+1) :=
  ⟨Scale.shrink (H.batch n (Merkle.frame n id (.branch x y))),
    ((store x).2 ++ a.bytes) ++ ((store y).2 ++ b.bytes),by
      rw [ByteArray.size_append,ByteArray.size_append,ByteArray.size_append,size n x hx,size n y hy,
        a.size,b.size,length]⟩

private theorem join_eq (hx : (Scale.expand a.digest).length = n)
    (hy : (Scale.expand b.digest).length = n) :
    materialize n (join H n id a b _ _ hx hy) =
      parent H n id (materialize n a) (materialize n b) := by
  simp only [materialize,join,parent]
  congr 1
  funext i row
  rw [decode,cut_eq _ _ _ (by rw [ByteArray.size_append,size n _ hx,a.size])]
  simp only [cut_eq _ _ _ (size n _ hx),cut_eq _ _ _ (size n _ hy),branch]
  have eq (s : Bits) (ok : s.length = n) : (n,(store s).2) = store s :=
    Prod.ext ok.symm rfl
  rw [eq _ hx,eq _ hy]

variable (f : Index d → ByteArray)

private def block : (h : Nat) → Nat → Nat → Option (Segment n h)
  | 0, offset, _ => some ⟨f (fun j => offset.testBit j.val),ByteArray.empty,rfl⟩
  | h+1, offset, stride => do
    let left ← block h offset (stride*2)
    let right ← block h (offset+stride) (stride*2)
    let x := Scale.expand left.digest
    let y := Scale.expand right.digest
    if hx : x.length = n then
      if hy : y.length = n then some (join H n id left right x y hx hy)
      else none
    else none

private theorem block_eq (h offset stride : Nat) (s : Segment n h)
    (ok : block H n id f h offset stride = some s) :
    materialize n s = walk H n id f h offset stride := by
  induction h generalizing offset stride with
  | zero =>
    rw [block] at ok
    cases ok
    rfl
  | succ h ih =>
    rw [block] at ok
    cases e : block H n id f h offset (stride*2) with
    | none => simp [e] at ok
    | some left =>
      cases g : block H n id f h (offset+stride) (stride*2) with
      | none => simp [e,g] at ok
      | some right =>
        simp only [e,g,Option.bind_eq_bind,Option.bind] at ok
        split at ok
        · split at ok
          · cases ok
            rw [join_eq,ih _ _ _ e,ih _ _ _ g]
            simp only [walk,Task.spawn,ite_self]
          · contradiction
        · contradiction

private def small (h offset stride : Nat) : Nodes h :=
  match block H n id f h offset stride with
  | some s => materialize n s
  | none => walk H n id f h offset stride

private theorem small_eq (h offset stride : Nat) :
    small H n id f h offset stride = walk H n id f h offset stride := by
  unfold small
  split
  · exact block_eq H n id f _ _ _ _ ‹_›
  · rfl

def build : (h : Nat) → Nat → Nat → Nodes h
  | 0, offset, stride => small H n id f 0 offset stride
  | h+1, offset, stride =>
    if h < 8 then small H n id f (h+1) offset stride
    else if stride < 16 then
      let right := Task.spawn fun _ => build h (offset+stride) (stride*2)
      parent H n id (build h offset (stride*2)) right.get
    else parent H n id (build h offset (stride*2)) (build h (offset+stride) (stride*2))

theorem build_eq (h offset stride : Nat) :
    build H n id f h offset stride = walk H n id f h offset stride := by
  induction h generalizing offset stride with
  | zero => rw [build,small_eq]
  | succ h ih =>
    rw [build]
    split
    · rw [small_eq]
    · simp only [walk,ih,Task.spawn,ite_self]

end Heap
private def fromAddresses (H : Blocks) (n id d : Nat) (f : Index d → ByteArray) :=
  Heap.build H n id f d 0 1

@[csimp] theorem collect_fast : @collect = @fromAddresses := by
  funext H n id d f
  rw [fromAddresses,Heap.build_eq]
  exact (walk_eq H n id f d 0 1 f (by intro i; simp; rfl)).symm

end Uxn.ZK.Transparent.Compact

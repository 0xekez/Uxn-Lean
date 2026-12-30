import ZKVM.Transparent.System

/-! A tree retains packed sibling digests and a path function. The
payload used to open a leaf is supplied after the challenges are known.
In particular the path functions retain neither the producing columns
nor the frame passed to SHAKE. -/
namespace Uxn.ZK.Transparent.Compact
open Proof.RO.Merkle (Index Path)
open Proof.RO
open Proof.Protocol
open Proof.Universal
open Proof.Seed (Blocks)
open private Proof.Seed.Resident.build from ZKVM.Proof.Seed.Cached

structure Nodes (d : Nat) where
  digest : ByteArray
  path : Index d → Bits → Path d

variable (H : Blocks) (n id : Nat) {d : Nat}

def Nodes.tree (t : Nodes d) (rows : Index d → Bits) : Merkle.Tree d :=
  ⟨Scale.expand t.digest,fun i => t.path i (rows i)⟩

private def store (s : Bits) : Nat × ByteArray :=
  (s.length,⟨(Proof.Serial.pack ((s.length+7)/8) s).toArray⟩)

private def read (a : Nat × ByteArray) :=
  (a.2.data.toList.flatMap Proof.Serial.unpack).take a.1

private theorem read_store (s : Bits) : read (store s) = s := by
  simp only [read,store,List.toList_toArray]
  exact Proof.Serial.unpack_pack _ s (by omega)

/-- Each branch keeps only the two path functions and their packed
sibling digests. It can release both of the unpacked root buffers. -/
@[noinline] private def branch (x y : Nat × ByteArray)
    (left right : Index d → Bits → Path d) (i : Index (d+1)) (row : Bits) : Path (d+1) :=
  let j := fun k => i k.succ
  if i 0 then .next (right j row) (read x)
  else .next (left j row) (read y)

@[noinline] def parent (a b : Nodes d) : Nodes (d+1) :=
  let x := Scale.expand a.digest
  let y := Scale.expand b.digest
  ⟨Scale.shrink (H.batch n (Merkle.frame n id (.branch x y))),
    branch (store x) (store y) a.path b.path⟩

private theorem parent_tree (a b : Nodes d) (rows : Index (d+1) → Bits) :
    (parent H n id a b).tree rows =
      Merkle.parent (a.tree (Merkle.subtree rows false)) (b.tree (Merkle.subtree rows true))
        (H.batch n (Merkle.frame n id (.branch (Scale.expand a.digest) (Scale.expand b.digest)))) := by
  simp only [Nodes.tree,parent,Scale.expand_shrink,Merkle.parent]
  congr 1
  funext i
  have eq : Fin.cons (α := fun _ => Bool) (i 0) (fun j => i j.succ) = i :=
    Fin.cons_self_tail i
  unfold Merkle.subtree branch
  simp only [read_store]
  cases e : i 0 <;> simp only [e] at eq <;> simp [eq]

def collect : (d : Nat) → (Index d → ByteArray) → Nodes d
  | 0, f => ⟨f Fin.elim0,fun _ row => .leaf row⟩
  | d+1, f => parent H n id (collect d (fun i => f (Fin.cons false i)))
    (collect d (fun i => f (Fin.cons true i)))

open private Geometry.Coset.child Geometry.Coset.child_row Geometry.Coset.address
  from ZKVM.Proof.Universal.Coset

/-- Numeric addresses avoid a chain of nested `Fin.cons` closures
when a leaf needs to read a coordinate many times. -/
private def walk (f : Index d → ByteArray) : (h : Nat) → Nat → Nat → Nodes h
  | 0, a, _ => ⟨f (fun j => a.testBit j.val),fun _ row => .leaf row⟩
  | h+1, a, s =>
    if s < 16 then
      let right := Task.spawn fun _ => walk f h (a+s) (s*2)
      parent H n id (walk f h a (s*2)) right.get
    else parent H n id (walk f h a (s*2)) (walk f h (a+s) (s*2))

private theorem walk_eq (f : Index d → ByteArray) (h a s : Nat) (g : Index h → ByteArray)
    (eq : ∀ i : Fin (2^h), f (fun j => (a+s*i.val).testBit j.val) = g (Geometry.Coset.addr h i)) :
    walk H n id f h a s = collect H n id h g := by
  induction h generalizing a s with
  | zero =>
    have same : Geometry.Coset.addr 0 0 = Fin.elim0 := funext fun j => j.elim0
    have first := eq 0
    simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero,same] at first
    rw [walk,collect,first]
  | succ h ih =>
    have step (b : Bool) (i : Fin (2^h)) := eq (Geometry.Coset.child b i)
    simp only [Geometry.Coset.address,Geometry.Coset.child_row,Proof.Proximity.Cube.push] at step
    have left := ih a (s*2) (fun j => g (Fin.cons false j)) (step false)
    have right := ih (a+s) (s*2) (fun j => g (Fin.cons true j)) (step true)
    simp only [walk,Task.spawn,left,right,ite_self]
    rfl

def leaf (data : Bits) := Scale.shrink (H.batch n (Merkle.frame n id (.leaf data)))

theorem tree_eq (rows : Index d → Bits) :
    (collect H n id d (leaf H n id ∘ rows)).tree rows =
      Proof.Seed.Resident.build H n id d rows := by
  induction d with
  | zero =>
    simp only [collect,Nodes.tree,Function.comp_apply,leaf,Scale.expand_shrink,
      Proof.Seed.Resident.build]
    congr 1
    funext i
    have eq : i = Fin.elim0 := funext fun j => j.elim0
    subst i
    rfl
  | succ d ih =>
    rw [collect,parent_tree,Proof.Seed.Resident.build,
      ← ih (Merkle.subtree rows false),← ih (Merkle.subtree rows true)]
    rfl

def publish (t : Nodes d) (rows : Index d → Bits) (extra : Nat)
    (label : Bits) (ls : List Layer) : Layer :=
  let tree := t.tree rows
  let c : Commit := ⟨label,tree.root,extra⟩
  ⟨d,id,tree,label,extra,H.batch (c.width n) (Proof.Protocol.frame n c (ls.map Layer.message))⟩

end Uxn.ZK.Transparent.Compact

import ZKVM.Transparent.Spine

/-! Reduce all sixteen leaf hashes of a row before storing its root.
The traversal releases two vectors of child roots at each merge. The
upper tree therefore never owns an array of all sixteen cosets. -/
namespace Uxn.ZK.Transparent.Spine
open Proof.RO.Merkle (Index)
open Proof.Universal (Scale.expand Scale.shrink Scale.expand_shrink)
open Proof.Universal.Adjacent (row index row_index)
open Proof.Additive (Label)
open Proof.Segmented.Gates (distribute distribute_eq)
open Branch (Plan Digest)
open Compact (Nodes)
variable {n id h d : Nat}

abbrev Row (n h : Nat) := Vector (Digest n) (2^h)

def get (v : Row n h) (i : Index h) := Scale.shrink (v.get (index (h := h) i)).bits

variable (p : Plan n id)

@[noinline] def merge (a b : Row n h) : Row n h :=
  distribute 4 fun i => p.hash (a.get i) (b.get i)

theorem merge_eq (a b : Row n h) (i : Index h) :
    get (merge p a b) i =
      Scale.shrink (publicHash.batch n (Proof.RO.Merkle.frame n id
        (.branch (Scale.expand (get a i)) (Scale.expand (get b i))))) := by
  simp only [get,merge,distribute_eq,Scale.expand_shrink]
  have atIndex {m : Nat} {α : Type} (f : Fin m → α) (j : Fin m) :
      (Vector.ofFn f).get j = f j := Vector.getElem_ofFn j.isLt
  rw [atIndex,p.same]

@[noinline] def reduce : {d : Nat} → (Index d → Row n h) → Row n h
  | 0, f => f Fin.elim0
  | _+1, f =>
    merge p (reduce (fun i => f (Fin.cons false i))) (reduce (fun i => f (Fin.cons true i)))

theorem reduce_eq (f : Index d → Row n h) (i : Index h) :
    get (reduce p f) i =
      (Compact.collect publicHash n id d (fun b => get (f b) i)).digest := by
  induction d with
  | zero => rfl
  | succ d ih => rw [reduce,merge_eq,ih,ih,Compact.collect]; rfl

variable (g : Index (h+4) → ByteArray)

def Correct (g : Index (h+4) → ByteArray) (f : Label → Row n h) :=
  ∀ (b : Label) (i : Index h), get (f b) i = g (Fin.append i b)

theorem reduced (f : Label → Row n h) (same : Correct g f) :
    get (reduce p f) = rows n id g := by
  funext i
  rw [reduce_eq,rows,bottom]
  unfold Correct at same
  simp only [same]

@[noinline] def upper (v : Row n h) : Store h :=
  .upper (Crown.collect p (fun i => v.get (index (h := h) i)))

theorem upper_eq (v : Row n h) (same : get v = rows n id g) :
    Store.use n id (upper p v) g = Compact.collect publicHash n id (h+4) g := by
  rw [upper,Store.use,Crown.collect_eq]
  exact (congrArg (fun f => restore n id g (Compact.collect publicHash n id h f)) same).trans
    (restore_eq n id g)

variable (aligned : n%8 = 0) (data : Index h → Bits) (f : Fin (2^h) → ByteArray)
  (eq : ∀ i, f (index (h := h) i) = Compact.leaf publicHash n id (data i))

@[noinline] def make : Row n h :=
  distribute 4 fun i =>
    Branch.ofBits (Scale.expand (f i)) (by
      have step := eq (row h i)
      rw [Proof.Universal.Adjacent.index_row] at step
      rw [step,Compact.leaf,Scale.expand_shrink,Branch.count]) aligned

include eq in
theorem make_eq (i : Index h) :
    get (make aligned data f eq) i = Compact.leaf publicHash n id (data i) := by
  have atIndex {m : Nat} {α : Type} (f : Fin m → α) (j : Fin m) :
      (Vector.ofFn f).get j = f j := Vector.getElem_ofFn j.isLt
  simp only [get,make,distribute_eq,atIndex,Branch.ofBits_eq]
  erw [eq i]
  simp only [Compact.leaf,Scale.expand_shrink]

end Uxn.ZK.Transparent.Spine

import ZKVM.Proof.Universal.Scale.Oracle

/-! Sibling digests occupy byte arrays. A row provider supplies the
exact Merkle key through a thunk and may route by a short prefix. -/
namespace Uxn.ZK.Proof.Universal.Scale
open RO Protocol Streaming
variable {S : Type} (db : Store S) {h : Nat}

structure Tree (h : Nat) where
  value : ByteArray
  path : Merkle.Index h → Bits → Merkle.Path h
  leaf : Merkle.Index h → Bits

namespace Tree

def view (a : Tree h) : Skeleton h := ⟨expand a.value,a.path,a.leaf⟩

@[noinline] def tip (d : ByteArray) : Tree 0 :=
  ⟨d,fun _ => .leaf,fun _ => expand d⟩

def parent (l r : Tree h) (d : Bits) : Tree (h+1) :=
  ⟨shrink d,fun i data =>
    let j := fun k => i (Fin.succ k)
    if i 0 then .next (r.path j data) (expand l.value)
    else .next (l.path j data) (expand r.value),
   fun i => (if i 0 then r else l).leaf (fun j => i j.succ)⟩

theorem parent_view (l r : Tree h) (d : Bits) :
    (parent l r d).view = Skeleton.parent l.view r.view d := by
  simp only [parent,view,Skeleton.parent,expand_shrink]
  congr 1
  funext i
  split <;> rfl

end Tree

structure Row where
  get : Unit → Bits
  key : Nat → Nat → Journal.Frame
  valid : ∀ n id, (key n id).get () = Merkle.frame n id (.leaf (get ()))

def data (r : Merkle.Index h → Row) := fun i => (r i).get ()

def build (n id : Nat) :
    (h : Nat) → (Merkle.Index h → Row) → StateM S (Tree h)
  | 0, r => do
    let d ← db.read n ((r Fin.elim0).key n id)
    return Tree.tip (shrink d)
  | h+1, r => do
    let a ← build n id h (fun i => r (prepend false i))
    let b ← build n id h (fun i => r (prepend true i))
    let d ← db.read n (branch n id a.value b.value)
    return Tree.parent a b d

private theorem read_row (n id : Nat) (r : Row) (s : S) :
    let z := db.read n (r.key n id) s
    (z.1,db.oracle z.2) = Merkle.hash n id (.leaf (r.get ())) (db.oracle s) := by
  simpa only [r.valid,Merkle.hash] using db.read_eq n (r.key n id) s

private theorem read_parent (n id : Nat) (l r : Tree h) (s : S) :
    let z := db.read n (branch n id l.value r.value) s
    (z.1,db.oracle z.2) = Merkle.hash n id (.branch l.view.root r.view.root) (db.oracle s) :=
  db.read_eq n _ s

theorem build_eq (n id h : Nat) (r : Merkle.Index h → Row) (s : S) :
    let z := build db n id h r s
    (z.1.view.fill (data r),db.oracle z.2) = Merkle.build n id h (data r) (db.oracle s) := by
  induction h generalizing s with
  | zero =>
    have eq : (fun i => Merkle.Path.leaf (data r i)) =
        (fun _ : Merkle.Index 0 => Merkle.Path.leaf ((r Fin.elim0).get ())) := by
      funext i
      rw [Subsingleton.elim i Fin.elim0]
      rfl
    simp only [build,Merkle.build,then_eq,pure_eq,Tree.view,Tree.tip,expand_shrink,
      Skeleton.fill,eq]
    unfold data
    rw [← read_row db n id (r Fin.elim0) s]
  | succ h ih =>
    have split (b : Bool) :
        Merkle.subtree (data r) b = data (fun i => r (prepend b i)) := by
      simp only [prepend_eq]
      rfl
    rw [build,Merkle.build]
    simp only [then_eq,pure_eq,split,← ih,Tree.parent_view,Skeleton.parent_fill]
    simp only [Skeleton.fill,← read_parent]
    rfl

theorem build_ext (n id h : Nat) (r : Merkle.Index h → Row) (s : S) :
    Extends (db.oracle s) (db.oracle (build db n id h r s).2) := by
  have ok := ((Merkle.build_reads n id h (data r)).stable (db.oracle s)).1
  rw [← build_eq] at ok
  exact ok

theorem leaf_stable (n id h : Nat) (rows : Merkle.Index h → Row)
    (s : S) (g : Oracle) (ext : Extends (db.oracle (build db n id h rows s).2) g)
    (i : Merkle.Index h) :
    Merkle.hash n id (.leaf (data rows i)) g = ((build db n id h rows s).1.leaf i,g) := by
  induction h generalizing s with
  | zero =>
    rw [Subsingleton.elim i Fin.elim0]
    have ok := ((Block.digest_reads n (Merkle.frame n id (.leaf (data rows Fin.elim0)))).stable (db.oracle s)).2
    let d := data rows Fin.elim0
    have eq : (Block.digest n (Merkle.frame n id (.leaf d)) (db.oracle s)) =
        ((build db n id 0 rows s).1.leaf Fin.elim0,db.oracle (build db n id 0 rows s).2) := by
      have u := read_row db n id (rows Fin.elim0) s
      simp only [build,then_eq,pure_eq,Tree.tip,expand_shrink]
      exact u.symm
    rw [eq] at ok
    exact ok g ext
  | succ h ih =>
    let a := fun j => rows (prepend false j)
    let b := fun j => rows (prepend true j)
    let l := build db n id h a s
    let r := build db n id h b l.2
    let top := Merkle.frame n id (.branch l.1.view.root r.1.view.root)
    have v := ((Block.digest_reads n top).stable (db.oracle r.2)).1
    change Extends _ (Merkle.hash n id (.branch l.1.view.root r.1.view.root) _).2 at v
    rw [← read_parent db n id l.1 r.1 r.2] at v
    have re : Extends (db.oracle r.2) g := v.trans ext
    have le : Extends (db.oracle l.2) g := (build_ext db n id h b l.2).trans re
    let j : Merkle.Index h := fun k => i k.succ
    have ij : prepend (i 0) j = i := by
      rw [prepend_eq]
      funext k
      cases k using Fin.cases <;> simp [j]
    change _ = ((if i 0 then r.1 else l.1).leaf j,g)
    cases e : i 0 <;> rw [e] at ij
    · have val : data rows i = data a j := congrArg (data rows) ij.symm
      rw [val]
      exact ih a _ le j
    · have val : data rows i = data b j := congrArg (data rows) ij.symm
      rw [val]
      exact ih b _ re j

end Uxn.ZK.Proof.Universal.Scale

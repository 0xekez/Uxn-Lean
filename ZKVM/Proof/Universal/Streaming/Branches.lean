import ZKVM.Proof.Universal.Streaming.Opening

/-! Keep sibling hashes and per-leaf digest answers separately from the
leaf contents. This lets us fill the selected paths after the challenges,
when a batch inverse can share its work across several openings. -/
namespace Uxn.ZK.Proof.Universal.Streaming
open RO Protocol Proximity Geometry Circuit Transform Uxn.ZK.Proof.Additive
open private Stream.Deferred Stream.Deferred.data Stream.Deferred.short
  Stream.preview Stream.preview_eq Stream.defer Stream.framed Stream.group Stream.group_eq
  from ZKVM.Proof.Universal.LazyRows

variable {c h k : Nat}

structure Skeleton (h : Nat) where
  root : Bits
  path : Merkle.Index h → Bits → Merkle.Path h
  leaf : Merkle.Index h → Bits

namespace Skeleton

def fill (t : Skeleton h) (rows : Merkle.Index h → Bits) : Merkle.Tree h :=
  ⟨t.root,fun i => t.path i (rows i)⟩

def parent (l r : Skeleton h) (d : Bits) : Skeleton (h+1) :=
  ⟨d,fun i data =>
    let j := fun k => i (Fin.succ k)
    if i 0 then .next (r.path j data) l.root else .next (l.path j data) r.root,
   fun i => (if i 0 then r else l).leaf (fun j => i j.succ)⟩

theorem parent_fill (l r : Skeleton h) (d : Bits) (rows : Merkle.Index (h+1) → Bits) :
    (parent l r d).fill rows = Merkle.parent (l.fill (fun i => rows (prepend false i)))
      (r.fill (fun i => rows (prepend true i))) d := by
  simp only [parent,fill,Merkle.parent]
  congr 1
  funext i
  have eq : prepend (i 0) (fun j => i j.succ) = i := by
    rw [prepend_eq]
    funext j
    cases j using Fin.cases <;> simp
  cases a : i 0 <;> rw [a] at eq <;> simp only [Bool.false_eq_true,if_true,if_false,eq]

end Skeleton

def build (n id : Nat) :
    (h : Nat) → (Merkle.Index h → Stream.Deferred) → Stream.Run (Skeleton h)
  | 0, rows => do
    let d ← Stream.group n (Stream.framed n id (rows Fin.elim0))
    return ⟨d,fun _ => .leaf,fun _ => d⟩
  | h+1, rows => do
    let a ← build n id h (fun i => rows (prepend false i))
    let b ← build n id h (fun i => rows (prepend true i))
    return Skeleton.parent a b (← Stream.digest n (Merkle.frame n id (.branch a.root b.root)))

def data (rows : Merkle.Index h → Stream.Deferred) (i : Merkle.Index h) : Bits :=
  Stream.Deferred.data (rows i) ()

theorem bind_apply (a : Stream.Run α) (f : α → Stream.Run β) (s : Journal.State) :
    (a >>= f) s = f (a s).1 (a s).2 := rfl

theorem pure_apply (a : α) (s : Journal.State) :
    (pure a : Stream.Run α) s = (a,s) := rfl

theorem build_eq (n id h : Nat) (rows : Merkle.Index h → Stream.Deferred) (s : Journal.State) :
    let z := build n id h rows s
    (z.1.fill (data rows),z.2) = Stream.build n id h (data rows) s := by
  induction h generalizing s with
  | zero =>
    have eq : (fun i => Merkle.Path.leaf (data rows i)) =
        (fun _ : Merkle.Index 0 => Merkle.Path.leaf (data rows Fin.elim0)) := by
      funext i
      rw [Subsingleton.elim i Fin.elim0]
    simp only [build,Stream.build,Stream.leaf,Stream.group_eq,bind_apply,pure_apply,
      Skeleton.fill,eq]
    rfl
  | succ h ih =>
    have split (b : Bool) :
        (fun i => data rows (prepend b i)) =
          data (fun i => rows (prepend b i)) := rfl
    rw [build,Stream.build]
    simp only [bind_apply,pure_apply,split,← ih,Skeleton.parent_fill]
    rfl

theorem build_same (n id h : Nat) (rows : Merkle.Index h → Stream.Deferred) (s : Journal.State) :
    let z := build n id h rows s
    (z.1.fill (data rows),z.2.oracle) = Merkle.build n id h (data rows) s.oracle := by
  rw [← Stream.build_eq n id h (data rows) s,← build_eq]

theorem build_ext (n id h : Nat) (rows : Merkle.Index h → Stream.Deferred) (s : Journal.State) :
    Extends s.oracle (build n id h rows s).2.oracle := by
  have ok := ((Merkle.build_reads n id h (data rows)).stable s.oracle).1
  rw [← build_same] at ok
  exact ok

theorem leaf_stable (n id h : Nat) (rows : Merkle.Index h → Stream.Deferred)
    (s : Journal.State) (g : Oracle) (ext : Extends (build n id h rows s).2.oracle g)
    (i : Merkle.Index h) :
    Merkle.hash n id (.leaf (data rows i)) g = ((build n id h rows s).1.leaf i,g) := by
  induction h generalizing s with
  | zero =>
    rw [Subsingleton.elim i Fin.elim0]
    have ok := ((Block.digest_reads n (Merkle.frame n id (.leaf (data rows Fin.elim0)))).stable s.oracle).2
    let d := data rows Fin.elim0
    have eq : (Block.digest n (Merkle.frame n id (.leaf d)) s.oracle) =
        ((build n id 0 rows s).1.leaf Fin.elim0,(build n id 0 rows s).2.oracle) := by
      exact congrArg (fun z => (z.1.root,z.2)) (build_same n id 0 rows s).symm
    rw [eq] at ok
    exact ok g ext
  | succ h ih =>
    let a := fun j => rows (prepend false j)
    let b := fun j => rows (prepend true j)
    let l := build n id h a s
    let r := build n id h b l.2
    let top := Merkle.frame n id (.branch l.1.root r.1.root)
    have v := ((Block.digest_reads n top).stable r.2.oracle).1
    rw [← Stream.digest_eq _ _ r.2] at v
    have re : Extends r.2.oracle g := v.trans ext
    have le : Extends l.2.oracle g := (build_ext n id h b l.2).trans re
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

end Uxn.ZK.Proof.Universal.Streaming

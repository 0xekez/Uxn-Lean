import ZKVM.Transparent.Crown

/-! The last four path steps select one of sixteen cosets. A prover
can retain a tree of row roots and fill in the last four levels only
for the rows it opens. This lemma keeps the original tree order. -/
namespace Uxn.ZK.Transparent.Spine
open Proof.RO.Merkle (Index Path)
open Proof.Universal
open Compact (Nodes)
open private Compact.branch from ZKVM.Transparent.Tree

variable {h : Nat} (n id : Nat)

private def low (x : Index (h+4)) : Index h := fun i => x (Fin.castAdd 4 i)

private def high (x : Index (h+4)) : Index 4 := fun i => x (Fin.natAdd h i)

private def graft (p : Path 4) : {h : Nat} → Path h → Path (h+4)
  | _, .leaf _ => p
  | _, .next child bits => .next (graft p child) bits

def bottom (g : Index (h+4) → ByteArray) (i : Index h) :=
  Compact.collect publicHash n id 4 fun j => g (Fin.append i j)

def rows (g : Index (h+4) → ByteArray) (i : Index h) :=
  (bottom n id g i).digest

def restore (g : Index (h+4) → ByteArray) (upper : Nodes h) : Nodes (h+4) :=
  ⟨upper.digest,fun x a =>
    graft ((bottom n id g (low x)).path (high x) a) (upper.path (low x) [])⟩

private theorem append (b : Bool) (i : Index h) (j : Index 4) :
    Fin.append (Fin.cons b i) j = (Fin.cons b (Fin.append i j) : Index (h+4+1)) := by
  funext x
  cases x using Fin.addCases (m := h+1) (n := 4) with
  | left t =>
    rw [Fin.append_left]
    cases t using Fin.cases with
    | zero => rw [Fin.cons_zero]; rfl
    | succ t =>
      rw [Fin.cons_succ]
      change i t = Fin.cons (α := fun _ => Bool) b (Fin.append i j) (Fin.castAdd 4 t).succ
      rw [Fin.cons_succ,Fin.append_left]
  | right t =>
    rw [Fin.append_right]
    have e : (Fin.natAdd (h+1) t : Fin (h+4+1)) = (Fin.natAdd h t).succ :=
      Fin.ext (by simp; omega)
    rw [e,Fin.cons_succ,Fin.append_right]

private def side (g : Index (h+4+1) → ByteArray) (b : Bool) (i : Index (h+4)) :=
  g (Fin.cons b i)

private theorem slice (g : Index (h+1+4) → ByteArray) (b : Bool) (i : Index h) :
    bottom n id g (Fin.cons b i) = bottom n id (side g b) i := by
  simp only [bottom,append,side]

private theorem parent (g : Index (h+1+4) → ByteArray) (a b : Nodes h) :
    restore n id g (Compact.parent publicHash n id a b) =
      Compact.parent publicHash n id (restore n id (side g false) a) (restore n id (side g true) b) := by
  simp only [restore,Compact.parent]
  congr 1
  funext x data
  let tail : Index (h+4) := fun j => x j.succ
  have same : low x = Fin.cons (x 0) (low tail) := by
    funext j
    cases j using Fin.cases <;> simp [low,tail] <;> rfl
  have last : high x = high tail := by
    funext j
    apply congrArg x
    apply Fin.ext
    simp; omega
  simp only [same,last,Compact.branch,Fin.cons_zero,Fin.cons_succ]
  cases x 0 <;> simp only [Bool.false_eq_true,if_false,if_true,graft,slice] <;> rfl

theorem restore_eq (g : Index (h+4) → ByteArray) :
    restore n id g (Compact.collect publicHash n id h (rows n id g)) =
      Compact.collect publicHash n id (h+4) g := by
  induction h with
  | zero =>
    have empty (i : Index 0) : (Fin.append i : Index 4 → Index 4) = fun j => j := by
      funext j t
      have e : (Fin.natAdd 0 t : Fin 4) = t := Fin.ext (by simp)
      simpa only [e] using Fin.append_right i j t
    have hi (x : Index 4) : high (h := 0) x = x := by
      funext j
      apply congrArg x
      exact Fin.ext (by simp)
    rw [Compact.collect,restore]
    simp only [rows,bottom,empty,hi,graft]
  | succ h ih =>
    rw [Compact.collect,parent]
    conv => rhs; rw [Compact.collect]
    have step (b : Bool) :
        (fun i : Index h => rows n id g (Fin.cons b i)) = rows n id (side g b) := by
      funext i
      rw [rows,slice,rows]
    rw [step,step,ih,ih]
    rfl

inductive Store (h : Nat) where
  | full (tree : Nodes (h+4))
  | upper (tree : Nodes h)

def Store.use (s : Store h) (g : Index (h+4) → ByteArray) : Nodes (h+4) :=
  match s with
  | .full tree => tree
  | .upper tree => restore n id g tree

/-- The tree order puts all four label bits after the local row bits. -/
def needed (s : Store h) (ps : List (Index (h+4))) : List (Index (h+4)) :=
  match s with
  | .full _ => ps
  | .upper _ => ps.flatMap fun i =>
    List.ofFn fun j : Fin (2^4) => Fin.append (low i) (Proof.Universal.Adjacent.row 4 j)

end Uxn.ZK.Transparent.Spine

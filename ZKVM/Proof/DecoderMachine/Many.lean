import ZKVM.Proof.DecoderMachine.Catalog

/-! A unary prefix bounds the number of iterations, even for malformed
input. Each seek retains only a suffix of the original bit string. -/
namespace Uxn.ZK.Proof.Decoding.Parser
open Compiler Compute Uxn.ZK.Proof.Stream
variable {A I : Type} (p : Parser A) {u : Env I} {n : I → Nat} {s : I → Bits}

def seek : Nat → Bits → Bits
  | 0, s => s
  | n+1, s => (p.get (seek n s)).2

theorem seek_zero (s : Bits) : p.seek 0 s = s := rfl

theorem skip (n : Nat) (s : Bits) : p.seek (n+1) s = p.seek n (p.get s).2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [seek,ih]; rfl

def take (n : Nat) (s : Bits) := List.ofFn fun j : Fin n => (p.get (p.seek j.val s)).1

theorem taken (n : Nat) (s : Bits) : (p.take n s).length = n := List.length_ofFn

theorem readList (xs : List A) (rest : Bits) :
    let s := xs.flatMap p.put ++ rest
    (p.take xs.length s,p.seek xs.length s) = (xs,rest) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons,List.flatMap_cons,List.append_assoc,take,List.ofFn_succ,
      Fin.val_zero,Fin.val_succ,skip,seek_zero,p.read,Prod.mk.injEq] at *
    exact ⟨congrArg (x :: ·) ih.1,ih.2⟩

theorem suffix (count : Count u n) (input : Computes u s) :
    Computes u fun i => p.seek (n i) (s i) := by
  refine count.iterate (fun i j => p.seek j (s i)) input ⟨_,input.small,?_⟩
    (fun _ _ _ _ _ h => (p.compute h).second)
  intro i j le
  clear le
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact (p.shrinks _).trans ih

theorem entries (count : Count u n) (input : Computes u s) :
    Catalog u p.view (fun i => p.take (n i) (s i)) := by
  refine ⟨by simpa only [taken] using count,?_⟩
  intro J v g j l idx
  refine (p.compute (p.suffix idx (input.pull l))).first.congr fun k => ?_
  have eq (n : Nat) (w : Bits) (j : Fin (p.take n w).length) :
      (p.take n w).get j = (p.get (p.seek j.val w)).1 := by
    cases j
    simp [take]
  rw [eq]

def many : Parser (List A) where
  put := Code.listBits p.put
  view := listView p.view
  get s :=
    let (n,r) := nat.get s
    (p.take n r,p.seek n r)
  read xs rest := by
    simp only [Code.listBits,List.append_assoc,show Code.bits xs.length = nat.put xs.length from rfl,nat.read]
    exact p.readList xs rest
  shrinks s := by
    suffices h : ∀ n, (p.seek n (nat.get s).2).length ≤ s.length from h _
    intro n
    induction n with
    | zero => exact nat.shrinks s
    | succ n ih => exact (p.shrinks _).trans ih
  compute h := by
    have r := nat.compute h
    exact (p.entries r.first r.second).view.pair (p.suffix r.first r.second)

def product {B : Type} (q : Parser B) : Parser (A × B) where
  put v := p.put v.1 ++ q.put v.2
  view v := pair (p.view v.1) (q.view v.2)
  get s :=
    let (x,s) := p.get s
    let (y,s) := q.get s
    ((x,y),s)
  read a s := by simp only [List.append_assoc,p.read,q.read]
  shrinks s := (q.shrinks _).trans (p.shrinks _)
  compute h := by
    have r := p.compute h
    have t := q.compute r.second
    exact (r.first.pair t.first).pair t.second

end Uxn.ZK.Proof.Decoding.Parser

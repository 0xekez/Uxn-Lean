import ZKVM.Transparent.Spectrum
import ZKVM.Transparent.Tiles

/-! A byte budget for the persistent part of the witness transform.
Admit at most a small batch at a time. An overly wide column or a
missed admission is regenerated from the original function. -/
namespace Uxn.ZK.Transparent.Spectrum
open Proof.Additive (Table)
open private Tiles.parallel Tiles.parallel_eq from ZKVM.Transparent.Tiles

variable {w h k : Nat}

/-- Split on the low row bits. Many UXN columns repeat over an
entire page, and their transform vanishes on whole subtrees. -/
inductive Strips where
  | leaf (x : Block)
  | pair (l r : Strips)

abbrev Entry := Option Strips
abbrev Source (w h k : Nat) := Fin k → Table (BitVec w) h

private def single (t : Table (BitVec w) h) : Entry :=
  let top := peak t
  if top < 1 then some (.leaf (store 0 t)) else
  if top < 2^16 then some (.leaf (store 2 t)) else
  if top < 2^32 then some (.leaf (store 4 t)) else none

private def save : Nat → {d : Nat} → Table (BitVec w) d → Entry
  | 0, _, t => single t
  | _+1, _, .one a => single (.one a)
  | n+1, _, .pair l r => do
    return .pair (← save n l) (← save n r)

private def expand (w : Nat) : (d : Nat) → Strips → Table (BitVec w) d
  | d, .leaf x => load w d x
  | 0, .pair _ _ => .one 0
  | d+1, .pair l r => .pair (expand w d l) (expand w d r)

def read (t : Unit → Table (BitVec w) h) : Entry → Table (BitVec w) h
  | some x => expand w h x
  | none => t ()

private theorem read_single (t : Table (BitVec w) h) :
    read (fun _ => t) (single t) = t := by
  simp only [single]
  split
  · rw [read,expand]
    exact load_store 0 t (by decide) ‹_›
  split
  · rw [read,expand]
    exact load_store 2 t (by decide) ‹_›
  split
  · rw [read,expand]
    exact load_store 4 t (by decide) ‹_›
  · rfl

private theorem read_save (n : Nat) (t : Table (BitVec w) h) :
    read (fun _ => t) (save n t) = t := by
  induction n generalizing h with
  | zero => rw [save,read_single]
  | succ n ih =>
    cases t with
    | one x => rw [save,read_single]
    | pair u v =>
      have l := ih u
      have r := ih v
      cases hu : save n u <;> cases hv : save n v <;>
        simp [save,hu,hv,read,expand] at l r ⊢
      exact ⟨l,r⟩

def Strips.bytes : Strips → Nat
  | .leaf x => x.data.size
  | .pair l r => l.bytes + r.bytes

private def cost : Entry → Nat
  | some x => x.bytes
  | none => 0

def payloadBytes {m : Nat} (v : Vector Entry m) := (v.toList.map cost).sum

private theorem append_cost {a b m : Nat} (v : Vector Entry a) (u : Vector Entry b)
    (eq : a+b=m) :
    payloadBytes ((v ++ u).cast eq) = payloadBytes v + payloadBytes u := by
  subst m
  change payloadBytes (v ++ u) = _
  simp [payloadBytes]

variable (src : Source w h k)

private def chunk (a m : Nat) (ok : a+m ≤ k) : Vector Entry m :=
  Tiles.parallel fun i => save 4 (src ⟨a+i.val,by omega⟩)

private def build : Nat → (a m : Nat) → a+m ≤ k → Nat → Nat × Vector Entry m
  | 0, a, m, ok, room =>
    let v := chunk src a m ok
    let n := payloadBytes v
    if n ≤ room then (n,v) else (0,Vector.replicate m none)
  | d+1, a, m, ok, room =>
    let left := build d a (m/2) (by omega) room
    let right := build d (a+m/2) (m-m/2) (by omega) (room-left.1)
    (left.1+right.1,(left.2 ++ right.2).cast (by omega))

private theorem used (d a m : Nat) (ok : a+m ≤ k) (room : Nat) :
    let v := build src d a m ok room
    payloadBytes v.2 = v.1 ∧ v.1 ≤ room := by
  induction d generalizing a m room with
  | zero =>
    rw [build]
    generalize chunk src a m ok = v
    by_cases h : payloadBytes v ≤ room
    · simp [h]
    · simp only [if_neg h]
      simp [payloadBytes,cost]
  | succ d ih =>
    have l := ih a (m/2) (by omega) room
    have r := ih (a+m/2) (m-m/2) (by omega)
      (room-(build src d a (m/2) (by omega) room).1)
    dsimp only at l r
    rw [build]
    dsimp only
    refine ⟨?_,by omega⟩
    rw [append_cost,l.1,r.1]

private theorem restored (d a m : Nat) (ok : a+m ≤ k) (room i : Nat) (hi : i < m) :
    read (fun _ => src ⟨a+i,by omega⟩) (build src d a m ok room).2[i] = src ⟨a+i,by omega⟩ := by
  induction d generalizing a m room i with
  | zero =>
    rw [build]
    split
    · simp only [chunk,Tiles.parallel_eq,Vector.getElem_ofFn,read_save]
    · rw [Vector.getElem_replicate]; rfl
  | succ d ih =>
    rw [build]
    dsimp only
    rw [Vector.getElem_cast,Vector.getElem_append]
    split
    · apply ih
    · next bigger =>
      have eq : a+i = a+m/2+(i-m/2) := by omega
      simpa only [← eq] using ih (a+m/2) (m-m/2) (by omega)
        (room-(build src d a (m/2) (by omega) room).1) (i-m/2) (by omega)

@[noinline] def bank (room : Nat) :=
  (build src (k.log2-3) 0 k (by omega) room).2

theorem capacity (room : Nat) : payloadBytes (bank src room) ≤ room := by
  have h := used src (k.log2-3) 0 k (by omega) room
  exact h.1.trans_le h.2

@[noinline] def access (v : Vector Entry k) : Source w h k :=
  fun j => read (fun _ => src j) v[j.val]

theorem access_bank (room : Nat) : access src (bank src room) = src := by
  funext j
  simpa only [access,bank,Nat.zero_add] using
    restored src (k.log2-3) 0 k (by omega) room j.val j.isLt

end Uxn.ZK.Transparent.Spectrum

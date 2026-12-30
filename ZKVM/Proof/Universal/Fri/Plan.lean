import ZKVM.Proof.Universal.FriSupport
import ZKVM.Proof.Proximity.Queries

/-!
One scalar FRI tower with a degree-zero terminal. There are p commitments
before the tower starts. The application selects additional queries into
these p older layers and tests their answers against the top scalar.
Their positions are relative to the older layers, starting at the newest.
-/
namespace Uxn.ZK.Proof.Universal.Fri
open Proximity Protocol

abbrev Entries := List Protocol.Entry
abbrev Point := Position 0

structure Plan (f : Binary) (n p h : Nat) where
  domain : FriSupport.Layers f.K 0 h
  fits : n + (2*n + FriSupport.foldExtra n 0 h) ≤ f.width
  ask : Prefix → Point h → List Address
  eval : Prefix → Point h → f.K → List Bits → Bool

def row (xs : Entries) (a : Address) : Bits :=
  match xs[a.position]? with
  | none => []
  | some e => e.rows a.index

def read (f : Binary) (d : Bits) := f.read d

private def readFast (f : Binary) (d : Bits) :=
  let a := d.toArray
  f.encode (fun i => a[i.val]?.getD false)

@[csimp] theorem read_eq : read = readFast := by
  funext f d
  simp only [read,Binary.read,readFast,List.getElem?_toArray]

def word (f : Binary) (rows : Rows) (j : Nat) : Point j → f.K :=
  fun i => read f (rows i)

def words (f : Binary) (xs : Entries) (c : Commit) : Tables f.K 0
  | 0 => fun _ => read f c.data
  | j+1 =>
    match xs[j]? with
    | some e => word f e.rows (j+1)
    | none => fun _ => 0

def scalars (f : Binary) (ms : Prefix) (j : Nat) : f.K :=
  read f ((ms[j]?.map Message.reply).getD [])

variable {f : Binary} {n p h : Nat}
namespace Plan
variable (a : Plan f n p h)

def Holds (older : Entries) (i : Point h) (v : f.K) : Prop :=
  let ms := older.map Protocol.Entry.message
  a.eval ms i v ((a.ask ms i).map (row older)) = true

def Good (xs : Entries) (c : Commit) (i : Point h) : Prop :=
  FriSupport.GoodPath a.domain (words f xs c) (scalars f (xs.map Protocol.Entry.message)) i ∧
  a.Holds (xs.drop h) i (words f xs c h i)

def Supports (xs : Entries) (c : Commit) :=
  ∃ v ∈ rs (a.domain.points h) (degree 0 h),
    ∃ common : Point h → Prop,
      (FriSupport.failures common).card ≤ FriSupport.quarter 0 h ∧
      ∀ i, common i → words f xs c h i = v i ∧ a.Holds (xs.drop h) i (v i)

theorem terminal (xs : Entries) (c : Commit) :
    words f xs c 0 ∈ rs (a.domain.points 0) (degree 0 0) :=
  ⟨Polynomial.C (read f c.data),by simp,fun _ => by rw [words,Polynomial.eval_C]⟩

theorem recover {xs : Entries} {c : Commit}
    (safe : FriSupport.Safe a.domain (words f xs c) (scalars f (xs.map Protocol.Entry.message)))
    (small : (FriSupport.failures (a.Good xs c)).card ≤ FriSupport.quarter 0 h) :
    a.Supports xs c := by
  classical
  have subset : FriSupport.failures (FriSupport.GoodPath a.domain (words f xs c)
      (scalars f (xs.map Protocol.Entry.message))) ⊆ FriSupport.failures (a.Good xs c) := by
    intro i mem
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun pass => (Finset.mem_filter.mp mem).2 pass.1⟩
  obtain ⟨v,code,agree⟩ := FriSupport.recover _ _ _ safe (a.terminal xs c)
    ((Finset.card_le_card subset).trans small)
  refine ⟨v,code,_,small,?_⟩
  intro i good
  exact ⟨agree i good.1,(agree i good.1) ▸ good.2⟩

end Plan
end Uxn.ZK.Proof.Universal.Fri

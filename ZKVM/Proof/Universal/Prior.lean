import ZKVM.Proof.RO.Keys
import ZKVM.Proof.RO.Risk

/-! Index a raw oracle history by the common suffix of each digest.
The first 33 bits encode a position below 2^32. Longer positions use
the same index, with the rest of their unary quotient carried in the
suffix. No position or payload is truncated. -/
namespace Uxn.ZK.Proof.Universal.Prior
open RO

abbrev Page := Std.HashMap Bits Bool

/-- Keep the most recently updated page outside the map so that each
consecutive position can be added without hashing the payload. -/
structure Cursor where
  rest : Std.HashMap Bits Page
  suffix : Bits
  entries : Page

structure Index where
  current : Option Cursor

private def same (a b : Bits) : Bool :=
  withPtrEq a b (fun _ => a == b) (fun eq => by rw [eq]; exact BEq.rfl)

private def entries (ix : Index) (s : Bits) : Page :=
  match ix.current with
  | none => ∅
  | some c => if same c.suffix s then c.entries else c.rest[s]?.getD ∅

private def update (ix : Index) (s p : Bits) (v : Bool) : Index :=
  match ix.current with
  | none => ⟨some ⟨∅,s,(∅ : Page).insert p v⟩⟩
  | some c =>
    if same c.suffix s then ⟨some ⟨c.rest,s,c.entries.insert p v⟩⟩
    else
      let restored := c.rest[s]?.getD ∅
      ⟨some ⟨c.rest.insert c.suffix c.entries,s,restored.insert p v⟩⟩

private theorem update_eq (ix : Index) (s p : Bits) (v : Bool) (t : Bits) :
    entries (update ix s p v) t =
      if s = t then (entries ix t).insert p v else entries ix t := by
  rcases ix with ⟨_|c⟩
  · simp [entries,update,same,withPtrEq]
  · by_cases a : c.suffix = s
    · subst s
      by_cases b : c.suffix = t <;> simp [entries,update,same,withPtrEq,b]
    · by_cases b : s = t
      · subst t
        simp [entries,update,same,withPtrEq,a]
      · by_cases d : c.suffix = t <;>
          simp [entries,update,same,withPtrEq,Std.HashMap.getElem?_insert,a,b,Ne.symm b,d]

private def push (ix : Index) (x : Bits × Bool) : Index :=
  let p := x.1.take 33
  if p.length = 33 then update ix (x.1.drop 33) p x.2 else ix

def index (t : History) : Index :=
  t.reverse.foldl push ⟨none⟩

private def lookup (ix : Index) (k : Bits) : Option Bool :=
  (entries ix (k.drop 33))[k.take 33]?

private theorem indexed (t : History) (k : Bits) (long : 33 ≤ k.length) :
    lookup (index t) k = t.lookup k := by
  induction t with
  | nil => exact Std.HashMap.getElem?_empty
  | cons x t ih =>
    rcases x with ⟨a,v⟩
    rw [index,List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,
      List.lookup_cons,← ih]
    change lookup (push (index t) (a,v)) k = _
    by_cases eq : k = a
    · subst a
      simp only [lookup,push,List.length_take,Nat.min_eq_left long,if_true,update_eq,
        Std.HashMap.getElem?_insert,beq_self_eq_true]
    · rw [beq_eq_false_iff_ne.mpr eq]
      simp only [push,lookup]
      split
      · rw [update_eq]
        split
        · rename_i sameSuffix
          have diff : a.take 33 ≠ k.take 33 := by
            intro samePrefix
            apply eq
            exact (List.take_append_drop 33 k).symm.trans
              ((congrArg₂ List.append samePrefix.symm sameSuffix.symm).trans
                (List.take_append_drop 33 a))
          rw [Std.HashMap.getElem?_insert,beq_eq_false_iff_ne.mpr diff]
          rfl
        · rfl
      · rfl

structure Reader where
  get : Nat → Option Bool

/-- Read a whole digest after one page lookup. The data can remain
unevaluated when the initial oracle has no addressable entries. -/
@[noinline] def page (ix : Index) (data : Unit → Bits) : Reader :=
  match ix.current with
  | none => ⟨fun _ => none⟩
  | some _ =>
    let suffix := data ()
    let values := entries ix suffix
    ⟨fun j => if j < 2^32 then values[compact j]? else lookup ix (key suffix j)⟩

def find (ix : Index) (data : Unit → Bits) : Nat → Option Bool :=
  (page ix data).get

private theorem compact_length (j : Nat) : (compact j).length = 33 + j / 2^32 := by
  change (Code.wordBits (BitVec.ofNat 32 j) ++
    (List.replicate (j / 2^32) true ++ [false])).length = _
  simp [Code.wordBits]
  omega

private theorem page_lookup (ix : Index) (data : Unit → Bits) (j : Nat) :
    (page ix data).get j = lookup ix (key (data ()) j) := by
  rcases ix with ⟨_|c⟩
  · exact Std.HashMap.getElem?_empty.symm
  · simp only [page]
    split
    · rename_i small
      have len : (compact j).length = 33 := by
        rw [compact_length,Nat.div_eq_of_lt small,Nat.add_zero]
      rw [lookup,key,← len,List.take_left,List.drop_left]
    · rfl

theorem page_eq (t : History) (data : Unit → Bits) (j : Nat) :
    (page (index t) data).get j = t.lookup (key (data ()) j) := by
  rw [page_lookup,indexed]
  rw [key,List.length_append,compact_length]
  omega

theorem find_eq (t : History) (data : Unit → Bits) (j : Nat) :
    find (index t) data j = t.lookup (key (data ()) j) :=
  page_eq t data j

end Uxn.ZK.Proof.Universal.Prior

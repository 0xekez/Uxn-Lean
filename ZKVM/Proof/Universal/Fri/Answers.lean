import ZKVM.Proof.Universal.Fri.Plan

/-!
Index the opened data once. Each lookup must refer to the requested
layer and the complete bit string of its position. The index agrees
with first-match lookup even on malformed or duplicate answers.
-/
namespace Uxn.ZK.Proof.Universal.Fri
open Proximity Protocol

abbrev Fetch := Address → Option Bits

def openings (as : List Answer) : Fetch := fun a => lookup as a.position a.index

private def index (as : List Answer) :=
  as.reverse.foldl (fun m a => m.insert (a.position,List.ofFn a.index) a.data)
    (∅ : Std.HashMap (Nat × Bits) Bits)

@[macro_inline] def byIndex (as : List Answer) : Fetch :=
  let db := index as
  fun a => db[(a.position,List.ofFn a.index)]?

theorem openings_eq : openings = byIndex := by
  funext as a
  unfold openings byIndex lookup
  induction as with
  | nil => exact Std.HashMap.getElem?_empty.symm
  | cons x xs ih =>
    rw [index,List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,
      Std.HashMap.getElem?_insert,List.find?_cons]
    have same : ((x.position,List.ofFn x.index) == (a.position,List.ofFn a.index)) =
        requestAt a.position a.index x := rfl
    rw [same]
    cases requestAt a.position a.index x
    · exact ih
    · rfl

def Valid (xs : Entries) (get : Fetch) :=
  ∀ (a : Address) d, get a = some d → ∃ e, xs[a.position]? = some e ∧ e.rows a.index = d

def Covered (get : Fetch) (qs : List Address) :=
  ∀ a ∈ qs, (get a).isSome = true

variable {xs : Entries} {as : List Answer} {get : Fetch} {qs : List Address}

theorem valid (ok : ∀ x ∈ as, Answer.Valid xs x) : Valid xs (openings as) :=
  fun _ _ got => authenticated ok got

theorem Covered.of_subset {qs' : List Address} (all : Covered get qs) (sub : qs' ⊆ qs) :
    Covered get qs' := fun a mem => all a (sub mem)

def shift (k : Nat) (a : Address) : Address := {a with position := k+a.position}

theorem Valid.drop (ok : Valid xs get) (k : Nat) :
    Valid (xs.drop k) (get ∘ shift k) := by
  intro a d hit
  obtain ⟨e,found,eq⟩ := ok _ _ hit
  exact ⟨e,by rw [List.getElem?_drop]; exact found,eq⟩

theorem Valid.read (ok : Valid xs get) {a : Address} {d : Bits} (hit : get a = some d) :
    row xs a = d := by
  obtain ⟨e,found,eq⟩ := ok _ _ hit
  rw [row,found]
  exact eq

theorem Valid.read_all (ok : Valid xs get) {ds : List Bits} (hit : qs.mapM get = some ds) :
    qs.map (row xs) = ds := by
  induction qs generalizing ds with
  | nil => exact Option.some.inj hit
  | cons a qs ih =>
    rw [List.mapM_cons] at hit
    cases ha : get a with
    | none => simp [ha] at hit
    | some d =>
      cases ht : qs.mapM get with
      | none => simp [ht,ha] at hit
      | some tail =>
        simp [ha,ht] at hit
        rw [List.map_cons,ok.read ha,ih ht,hit]

theorem Covered.read_all (enough : Covered get qs) (ok : Valid xs get) :
    qs.mapM get = some (qs.map (row xs)) := by
  induction qs with
  | nil => rfl
  | cons a qs ih =>
    obtain ⟨d,hit⟩ := Option.isSome_iff_exists.mp (enough a (.head _))
    rw [List.mapM_cons,List.map_cons,hit,ok.read hit,ih (fun a m => enough a (.tail _ m))]
    rfl

def Sized (ls : List Layer) (qs : List Address) :=
  ∀ a ∈ qs, ∃ l, ls[a.position]? = some l ∧ l.height = a.height

theorem delivered {ls : List Layer} (sized : Sized ls qs) :
    Covered (openings (answers ls qs)) qs := by
  intro a mem
  obtain ⟨l,found,depth⟩ := sized a mem
  exact Proximity.delivered mem found depth

end Uxn.ZK.Proof.Universal.Fri

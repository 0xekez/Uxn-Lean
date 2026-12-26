import ZKVM.Proof.Universal.Paged.Span

/-! Per-frame spans support lookup. The global log records the order
needed to recover the specification's table. An opening cache overlays
these two indexes without changing any part of the logical oracle. -/
namespace Uxn.ZK.Proof.Universal.Paged
open RO Journal
open private Streaming.Valid Streaming.install Streaming.valid from
  ZKVM.Proof.Universal.Streaming.Groups

abbrev Book := Std.HashMap Frame (List Span)
abbrev Log := List (Frame × Span)

/-- The oracle table is an observation of the journal. No lookup
in the implementation expands this list. -/
def restore (r : Coins) (prior : History) : Log → History
  | [] => prior
  | (a,p)::xs => append r (restore r prior xs) (a.get ()) p.offset p.lo p.count

def locate (r : Coins) (j : Nat) (prior : Prior.Reader) : List Span → Option Bool
  | [] => prior.get j
  | p::xs => if p.lo ≤ j ∧ j < p.lo+p.count then some (r (p.offset+(j-p.lo)))
    else locate r j prior xs

private theorem locate_cons (r : Coins) (j : Nat) (prior : Prior.Reader) (p : Span)
    (xs : List Span) : locate r j prior (p::xs) = p.lookup r j (locate r j prior xs) := by
  rw [locate,Span.lookup]

def Matches (r : Coins) (t : History) (ix : Prior.Index) (book : Book) :=
  ∀ a : Frame, ∀ j, t.lookup (key (a.get ()) j) =
    locate r j (Prior.page ix a.get) (book[a]?.getD [])

private theorem Matches.push {r : Coins} {t : History} {ix : Prior.Index} {book : Book}
    (ok : Matches r t ix book) (a : Frame) (p : Span) (xs : List Span)
    (old : book[a]?.getD [] = xs) :
    Matches r (append r t (a.get ()) p.offset p.lo p.count) ix (book.insert a (p::xs)) := by
  intro b j
  rw [append_lookup,Std.HashMap.getElem?_insert,ok b j]
  by_cases same : a = b
  · subst b
    rw [if_pos rfl,if_pos (BEq.rfl),old,Option.getD_some,locate_cons]
  · simp [same]

structure State where
  tape : Coins
  used : Nat
  prior : History
  original : Prior.Index
  exactIndex : original = Prior.index prior
  log : Log
  book : Book
  matchesTable : Matches tape (restore tape prior log) original book
  openings : Streaming.CacheMap
  valid : Streaming.Valid (restore tape prior log) openings

def State.oracle (s : State) : Oracle := view s.tape s.used (restore s.tape s.prior s.log)

def start (g : Oracle) : State :=
  ⟨g.tape,0,g.table,Prior.index g.table,rfl,[],∅,
    by intro a j; rw [Std.HashMap.getElem?_empty]; exact (Prior.page_eq _ _ _).symm,
    ∅,by intro a v hit; simp at hit⟩

theorem start_eq (g : Oracle) : (start g).oracle = g := by
  simp [start,State.oracle,view,restore]

def refresh (s : State) (xs : List (Streaming.Answered s.oracle.table)) : State :=
  {s with
    openings := Streaming.install xs ∅
    valid := Streaming.valid xs ∅ (by intro a v hit; simp at hit)}

theorem refresh_eq (s : State) (xs : List (Streaming.Answered s.oracle.table)) :
    (refresh s xs).oracle = s.oracle := rfl

open private Block.ask_reads from ZKVM.Proof.RO.Digest in
private theorem retain (s : State) (a : Frame) (lo n : Nat)
    (miss : ∀ j, lo ≤ j → j < lo+n → s.oracle.table.lookup (key (a.get ()) j) = none) :
    Streaming.Valid (append s.tape s.oracle.table (a.get ()) s.used lo n) s.openings := by
  have ext := ((Block.ask_reads (Batch.requests (a.get ()) lo n)).stable s.oracle).1
  have eq := fresh s.tape s.used s.oracle.table a lo n miss
  change Batch.ask _ s.oracle = _ at eq
  rw [eq] at ext
  intro address v hit g more
  apply s.valid _ _ hit g
  exact fun k b known => more k b (ext k b known)

def push (s : State) (a : Frame) (lo n : Nat) (row : List Span)
    (old : s.book[a]?.getD [] = row)
    (miss : ∀ j, lo ≤ j → j < lo+n → s.oracle.table.lookup (key (a.get ()) j) = none) : State :=
  let p : Span := ⟨lo,n,s.used⟩
  ⟨s.tape,s.used+n,s.prior,s.original,s.exactIndex,(a,p)::s.log,s.book.insert a (p::row),
   s.matchesTable.push a p row old,s.openings,retain s a lo n miss⟩

theorem push_eq (s : State) (a : Frame) (lo n : Nat) (row : List Span) (old miss) :
    (draw s.tape s.used n,(push s a lo n row old miss).oracle) =
      Batch.ask (Batch.requests (a.get ()) lo n) s.oracle :=
  (fresh s.tape s.used s.oracle.table a lo n miss).symm

end Uxn.ZK.Proof.Universal.Paged

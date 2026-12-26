import ZKVM.Proof.Universal.Streaming.Groups

/-! A run of newly allocated keys of one frame. Its values are a slice
of the original tape. Expansion prepends them in reverse request order. -/
namespace Uxn.ZK.Proof.Universal.Paged
open RO Journal
open scoped Classical
open private Batch.ask_cons Batch.ask_append from ZKVM.Proof.RO.Machine

structure Span where
  lo : Nat
  count : Nat
  offset : Nat

def draw (r : Coins) (off n : Nat) := List.ofFn fun j : Fin n => r (off+j.val)

def append (r : Coins) (h : History) (data : Bits) (off lo : Nat) : Nat → History
  | 0 => h
  | n+1 => (key data (lo+n), r (off+n)) :: append r h data off lo n

def Span.lookup (p : Span) (r : Coins) (j : Nat) (other : Option Bool) :=
  if p.lo ≤ j ∧ j < p.lo+p.count then some (r (p.offset+(j-p.lo))) else other

theorem append_lookup (r : Coins) (h : History) (a : Frame) (off lo n : Nat)
    (b : Frame) (j : Nat) :
    (append r h (a.get ()) off lo n).lookup (key (b.get ()) j) =
      if a = b then (Span.mk lo n off).lookup r j (h.lookup (key (b.get ()) j))
      else h.lookup (key (b.get ()) j) := by
  induction n with
  | zero => simp [append,Span.lookup]
  | succ n ih =>
    rw [append,List.lookup_cons,ih]
    have eq : (key (b.get ()) j == key (a.get ()) (lo+n)) = decide (a = b ∧ j = lo+n) := by
      apply Bool.eq_iff_iff.mpr
      change (expand (j,b) == expand (lo+n,a)) = true ↔ _
      simp only [beq_iff_eq,Journal.injective.eq_iff,Prod.mk.injEq,decide_eq_true_eq]
      rw [and_comm,eq_comm (a := b)]
    rw [eq]
    by_cases same : a = b
    · subst b
      by_cases hit : j = lo+n
      · subst j
        simp [Span.lookup]
      · simp [Span.lookup,hit]
        split_ifs <;> first | rfl | omega
    · simp [same]

def view (r : Coins) (off : Nat) (h : History) : Oracle := ⟨fun j => r (off+j),h⟩

theorem fresh (r : Coins) (off : Nat) (h : History) (a : Frame) (lo n : Nat)
    (miss : ∀ j, lo ≤ j → j < lo+n → h.lookup (key (a.get ()) j) = none) :
    Batch.ask (Batch.requests (a.get ()) lo n) (view r off h) =
      (draw r off n,view r (off+n) (append r h (a.get ()) off lo n)) := by
  induction n with
  | zero => simp [Batch.requests,draw,Batch.ask]; rfl
  | succ n ih =>
    have no : (append r h (a.get ()) off lo n).lookup (key (a.get ()) (lo+n)) = none := by
      rw [append_lookup,if_pos rfl]
      simp [Span.lookup,miss (lo+n) (by omega) (by omega)]
    have step : Batch.requests (a.get ()) lo (n+1) =
        Batch.requests (a.get ()) lo n ++ [key (a.get ()) (lo+n)] := by
      simp [Batch.requests,List.range_succ]
    rw [step,Batch.ask_append,ih (fun j l lt => miss j l (by omega))]
    simp only [Batch.ask_cons,bit,Oracle.answer,view,no,Option.getD_none,Nat.add_zero,
      append,Nat.add_assoc, Function.comp_def, Nat.add_succ, Nat.succ_add]
    rw [draw,draw,List.ofFn_succ',List.concat_eq_append]
    rfl

theorem known (r : Coins) (off : Nat) (h : Oracle) (a : Frame) (n : Nat)
    (hit : ∀ j < n, h.table.lookup (key (a.get ()) j) = some (r (off+j))) :
    Block.digest n (a.get ()) h = (draw r off n,h) := by
  unfold Block.digest
  induction n with
  | zero => simp [Batch.requests,draw,Batch.ask]; rfl
  | succ n ih =>
    have step : Batch.requests (a.get ()) 0 (n+1) =
        Batch.requests (a.get ()) 0 n ++ [key (a.get ()) n] := by
      simp [Batch.requests,List.range_succ]
    rw [step,Batch.ask_append,ih (fun j lt => hit j (by omega))]
    simp only [Batch.ask_cons,bit,Oracle.answer,hit n (by omega)]
    rw [draw,draw,List.ofFn_succ',List.concat_eq_append]
    rfl

end Uxn.ZK.Proof.Universal.Paged

import ZKVM.Proof.RO.NodeRead

/-!
An oracle table determined *before* a Fiat–Shamir challenge. The
table is represented lazily. At each step its decoder consults only
earlier frames and follows the two explicit children of an observed
node. Missing rows are unconstrained defaults. All successful openings
must use the rows fixed by this one table, except on a scored event.
-/
namespace Uxn.ZK.Proof.RO.Merkle

def lookupFrame (n : Nat) (t : History) (d : Bits) : Option Bits :=
  (frames t).find? fun s => decide (2^(2*n) < (predicts s (asCoins d)).value (3*n) t)

def frozen (n : Nat) : {h : Nat} → History → Bits → Index h → Option Bits
  | 0, t, d, _ => do
    let .leaf data := Node.read (← lookupFrame n t d) | none
    some data
  | _+1, t, d, i => do
    let s ← lookupFrame n t d
    let .branch l r := Node.read s | none
    frozen n (Replies.before s t) (if i 0 then r else l) (fun j => i j.succ)

variable {Q n h id : Nat} {s d : Bits} {t g : History} {root : Bits → Bits}
    {a : Node} {i : Index h} {p : Path h}

private theorem lookup_eq (clean : Block.Clear Q n g) (old : t <:+ g)
    (hit : Block.Matches n t s (asCoins d)) : lookupFrame n t d = some s := by
  unfold lookupFrame
  cases e : List.find? _ _ with
  | none => exact (List.find?_eq_none.mp e s hit.active (decide_eq_true hit)).elim
  | some u =>
    have found := List.find?_some e
    simp only [decide_eq_true_eq] at found
    have other : Block.Matches n t u (asCoins d) := found
    rw [other.unique hit old clean]

theorem Recorded.prior (good : (references root).Good Q n g)
    (cut : Cut s t g) (name : asCoins d ∈ (references root).names s)
    (seen : Recorded g (3*n) id a d) :
    lookupFrame n t d = some (frame (3*n) id a) ∧
      Cut (frame (3*n) id a) (Replies.before (frame (3*n) id a) t) g := by
  have hit := good.timely cut name seen.answered
  exact ⟨lookup_eq good.clear cut.past hit,(first_cut hit.active).extend cut.past⟩

theorem Supported.frozen_at (good : (references root).Good Q n g)
    (cut : Cut s t g) (name : asCoins d ∈ (references root).names s)
    (opening : Supported g (3*n) id i p d) :
    frozen n t d i = some p.data := by
  induction p generalizing s t d with
  | leaf data =>
    have seen : Recorded g (3*n) id (.leaf data) d := opening
    rw [frozen,(seen.prior good cut name).1]
    simp [Node.read_frame,Path.data]
  | next child sibling ih =>
    obtain ⟨inner,below,above⟩ := opening
    obtain ⟨found,earlier⟩ := above.prior good cut name
    have next := ih earlier (child_named root (3*n) id (i 0) inner sibling) below
    rw [frozen,found]
    cases side : i 0 <;> simp [side,join,Node.read_frame,Path.data] at next ⊢ <;> exact next

theorem Supported.frozen (good : (references root).Good Q n g) (active : s ∈ frames g)
    (opening : Supported g (3*n) id i p (root s)) :
    Merkle.frozen n (Replies.before s g) (root s) i = some p.data :=
  opening.frozen_at good (first_cut active) (root_named root s)

end Uxn.ZK.Proof.RO.Merkle

import ZKVM.Transparent.RowBatch

/-! Closed counts used by the command line. In particular computing
the number of hashes on a receipt does not traverse the full trees.
The identities connect the formulas to the bit budgets used in the
security games. The last lemmas describe the time and space tradeoff
of the residual bands, in field elements only. -/
namespace Uxn.ZK.Transparent.Ledger
open Proof.RO.Merkle (nodeCount count_eq)
open Proof.Universal Proof.Universal.Circuit Proof.Universal.Geometry

private def folds : Nat → Nat
  | 0 => nodeCount 0
  | j+1 => nodeCount (j+1+3) + folds j

private theorem folds_eq (j : Nat) : folds j + j + 31 = 32*2^j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have e := count_eq (j+1+3)
    rw [show j+1+3+1 = j+5 by omega,Nat.pow_add] at e
    rw [folds,Nat.pow_succ]
    omega

def nodes (h : Nat) := 160*2^h - (h+35)

theorem nodes_eq (h : Nat) :
    nodes h = 3*nodeCount (h+4) + folds (h+1) := by
  have a := count_eq (h+4)
  have b := folds_eq (h+1)
  rw [show h+4+1 = h+5 by omega,Nat.pow_add] at a
  rw [Nat.pow_succ] at b
  unfold nodes
  omega

variable (n c h k l s : Nat)

private def single (e : Nat) := n + (2*n+e)
private def challenges (j : Nat) :=
  j * single n (FriSupport.foldExtra n 0 h) + single n (FriSupport.extra n 0 h)

private theorem rounds (j : Nat) :
    Queries.rounds n h j = folds j * (3*n) + challenges n h j := by
  induction j with
  | zero => simp [Queries.rounds,Queries.price,folds,challenges,single]
  | succ j ih =>
    rw [Queries.rounds,ih,folds]
    unfold Queries.price challenges single
    ring

def replies :=
  2 * single n (scalarExtra n c h) + single n (mixExtra n c h (k+l) s) +
    challenges n (h+1) (h+1)

theorem count :
    nodes h * (3*n) + replies n c h k l s = Queries.count n c h k l s := by
  rw [nodes_eq,Queries.count,rounds]
  unfold replies single Queries.price
  ring

def calls (x : PublicInput) (y : PublicOutput) :=
  let t := Limits.depth n x
  nodes t * (3*n) + replies n (uxn.cap n x y) t (uxn.width n x y) 14 (t+1)

theorem calls_eq (x : PublicInput) (y : PublicOutput) :
    calls n x y = Queries.budget n x y := count ..

def recompute (b : Nat) := 2^(b+1) - (b+2)

theorem recompute_eq (b : Nat) : recompute b = Crown.Frontier.extra b := by
  have := Crown.Frontier.extra_eq b
  unfold recompute
  omega

/-- When the coefficient cache is disabled, a shifted band uses
one full mask column for each base column. -/
def passes := Tiles.passes h + 2*2^Panels.tiers h + 3

theorem passes_le : passes h ≤ 19 + 2*(h+1)^2 := by
  have := Tiles.passes_le h
  have := Panels.replays h
  unfold passes
  omega

def band := k * 2^(h - Panels.tiers h)
def shiftedWork := k * 2^h * 2^Panels.tiers h

theorem cover : band h k * 2^Panels.tiers h = k * 2^h := by
  have le : Panels.tiers h ≤ h :=
    (min_le_left ..).trans (Nat.sub_le ..)
  rw [band,Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel le]

/-- This is a limitation of this particular schedule. Counting just
one shifted coset, the product is independent of the band count. -/
theorem tradeoff : band h k * shiftedWork h k = (k * 2^h)^2 := by
  rw [shiftedWork,Nat.mul_comm (k*2^h),← Nat.mul_assoc,cover,pow_two]

end Uxn.ZK.Transparent.Ledger

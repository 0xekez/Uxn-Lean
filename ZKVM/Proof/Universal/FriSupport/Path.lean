import ZKVM.Proof.Universal.FriSupport.Local
import ZKVM.Proof.Proximity.Amplify
import ZKVM.Proof.Proximity.Domain

/-!
The path through a binary fold follows the projection's slots. A failing
position has two failing preimages, so the tolerated fraction of failures
can stay at one quarter at every height. This works with a fixed terminal
degree, independently of the number of folds.
-/
namespace Uxn.ZK.Proof.Universal.FriSupport
open Proximity Finset
open scoped Classical

/-- Binary projections between consecutive folding domains. -/
structure Layers (K : Type) [Field K] (b h : Nat) where
  points : ∀ j, Position b j → K
  project : ∀ j < h, Projection (points (j+1)) (points j)

variable {K : Type} [Field K] {b h : Nat}

open private shrink smaller from ZKVM.Proof.Proximity.Domain in
def ofCube {f : Binary} (top : Cube f (h+(b+3))) : Layers f.K b h where
  points j := if le : j ≤ h then (top.atLevel j le).point else fun _ => 0
  project j lt := by
    rw [dif_pos (show j+1 ≤ h from lt),dif_pos lt.le]
    have lower : top.atLevel j lt.le =
        shrink (show j+1+(b+3) = j+(b+3)+1 by omega) (top.atLevel (j+1) lt) := by
      rw [Cube.atLevel,dif_neg lt.ne]
    rw [lower]
    exact smaller _ _

def quarter (b j : Nat) := 2 * (2^j * 2^b)

theorem quarter_succ (b j : Nat) : quarter b (j+1) = 2 * quarter b j := by
  rw [quarter,quarter,Nat.pow_succ',Nat.mul_assoc 2 (2^j)]

theorem four_quarters (b j : Nat) : 4 * quarter b j = Fintype.card (Position b j) := by
  rw [positions,quarter]
  ring

theorem room (b j : Nat) : 3 * quarter b j + degree b j < Fintype.card (Position b j) := by
  have := Nat.mul_pos (Nat.two_pow_pos j) (Nat.two_pow_pos b)
  rw [← four_quarters,quarter,degree]
  omega

variable (D : Layers K b h) (w : Tables K b) (z : Nat → K)

def Safe := ∀ j (lt : j < h),
  (D.project j lt).Supports (w (j+1)) (quarter b j) (degree b j) (z j)

theorem few {j : Nat} (lt : j < h) (f : Position b (j+1) → K) :
    ∃ bad : Finset K, bad.card ≤ Fintype.card (Position b j) + 1 ∧ ∀ a ∉ bad,
      (D.project j lt).Supports f (quarter b j) (degree b j) a :=
  (D.project j lt).support_exceptions f (rs_separated (D.project j lt).target (room b j))

def path : ∀ j ≤ h, Position b j → Prop
  | 0, _, _ => True
  | j+1, lt, i =>
    let s := D.project j lt
    let k := (s.slots i).1
    s.fold (w (j+1)) (z j) k = w j k ∧ path j (Nat.le_of_succ_le lt) k

def GoodPath : Position b h → Prop := path D w z h (le_refl h)

noncomputable def failures {I : Type} [Fintype I] (P : I → Prop) :=
  univ.filter (fun i => ¬ P i)

/-- Lift the two preimages of each position violating a necessary condition. -/
private theorem both {j : Nat} (lt : j < h)
    (bad : Finset (Position b j))
    (ok : ∀ i, path D w z (j+1) lt i → ((D.project j lt).slots i).1 ∉ bad) :
    2 * bad.card ≤ (failures (path D w z (j+1) lt)).card := by
  let slots := (D.project j lt).slots
  have size : (bad ×ˢ (univ : Finset Bool)).card = 2 * bad.card := by
    rw [card_product,card_univ,Fintype.card_bool,Nat.mul_comm]
  rw [← size]
  refine card_le_card_of_injOn slots.symm ?_ slots.symm.injective.injOn
  intro p mem
  refine mem_filter.mpr ⟨mem_univ _,fun pass => ok _ pass ?_⟩
  change (slots (slots.symm p)).1 ∈ bad
  rw [Equiv.apply_symm_apply]
  exact (mem_product.mp mem).1

theorem recover_at (safe : Safe D w z) (last : w 0 ∈ rs (D.points 0) (degree b 0))
    (j : Nat) (le : j ≤ h) (small : (failures (path D w z j le)).card ≤ quarter b j) :
    ∃ v ∈ rs (D.points j) (degree b j), ∀ i, path D w z j le i → w j i = v i := by
  induction j with
  | zero => exact ⟨_,last,fun _ _ => rfl⟩
  | succ j ih =>
    have lower := Nat.le_of_succ_le le
    rw [quarter_succ] at small
    have below := both D w z le (failures (path D w z j lower)) (by
      intro i pass miss
      exact (mem_filter.mp miss).2 pass.2)
    obtain ⟨v,mem,agree⟩ := ih lower (by omega)
    let f := (D.project j le).fold (w (j+1)) (z j)
    have inconsistent := both D w z le (misses f v) (by
      intro i pass miss
      exact mem_misses.mp miss (pass.1.trans (agree _ pass.2)))
    have close : distance f v ≤ quarter b j := by unfold distance; omega
    obtain ⟨u,code,hit⟩ := safe j le v mem close
    rw [degree_succ]
    exact ⟨u,code,fun i pass => hit i (pass.1.trans (agree _ pass.2))⟩

theorem recover (safe : Safe D w z) (last : w 0 ∈ rs (D.points 0) (degree b 0))
    (small : (failures (GoodPath D w z)).card ≤ quarter b h) :
    ∃ v ∈ rs (D.points h) (degree b h), ∀ i, GoodPath D w z i → w h i = v i :=
  recover_at D w z safe last h (le_refl h) small

end Uxn.ZK.Proof.Universal.FriSupport

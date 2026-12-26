import ZKVM.Proof.Universal.FriSupport.Path
import ZKVM.Proof.Proximity.Decode

/-!
Four independent paths per security bit suffice at any height. The final
sampling bound also applies to a conjunction of FRI and other tests at
the same position, as long as those tests are fixed before sampling.
-/
namespace Uxn.ZK.Proof.Universal.FriSupport
open Proximity Finset
open scoped Classical

abbrev Queries (n b h : Nat) := Fin (4*n) → Position b h

def bits (n b h : Nat) := (h+(b+3)) * (4*n)
def extra (n b h : Nat) := bits n b h - 3*n

@[macro_inline] def draw (n b h : Nat) (d : Bits) : Queries n b h :=
  let a := d.toArray
  fun i j => a[(h+(b+3))*i.val + j.val]?.getD false

theorem width (n b h : Nat) : n + (2*n + extra n b h) = bits n b h := by
  have large : 3*n ≤ bits n b h := by
    rw [bits, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  unfold extra
  omega

theorem injective (n b h : Nat) : InjectsAt (bits n b h) (draw n b h) := by
  intro d e hd he eq
  apply List.ext_get (hd.trans he.symm)
  intro i hi hj
  let w := h+(b+3)
  have pos : 0 < w := by unfold w; omega
  have within : i / w < 4*n :=
    (Nat.div_lt_iff_lt_mul pos).mpr (by rw [Nat.mul_comm]; exact hi.trans_eq hd)
  have same := congrFun (congrFun eq ⟨_,within⟩) ⟨_,Nat.mod_lt i pos⟩
  simp only [draw,show h+(b+3) = w from rfl,Nat.div_add_mod,List.getElem?_toArray,
    List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.getD_some] at same
  exact same

variable {K : Type} [Field K] {b h : Nat}

theorem sample (n : Nat) (P : Position b h → Prop) :
    ∃ bad : Finset (Queries n b h), bad.card * 2^n ≤ 2^bits n b h ∧
      ∀ q ∉ bad, (∀ i, P (q i)) → (failures P).card ≤ quarter b h := by
  by_cases small : (failures P).card ≤ quarter b h
  · exact ⟨∅,by simp,fun _ _ _ => small⟩
  have total := card_filter_add_card_filter_not (s := univ) P
  rw [card_univ,← four_quarters] at total
  unfold failures at small
  have bound := sample_bound (univ.filter P) n 4 (quarter b h) (by decide) (by omega)
  have size : Fintype.card (Position b h) = 2^(h+(b+3)) := by simp [Position]
  rw [four_quarters,size,← Nat.pow_mul] at bound
  exact ⟨_,bound,fun _ out pass => (out (inside_mem fun i =>
    mem_filter.mpr ⟨mem_univ _,pass i⟩)).elim⟩

theorem replies (n : Nat) (P : Position b h → Prop) :
    ∃ bad : List Bits, bad.length ≤ 2^(2*n + extra n b h) ∧
      ∀ d : Bits, d.length = bits n b h → d ∉ bad →
        (∀ i, P (draw n b h d i)) → (failures P).card ≤ quarter b h := by
  obtain ⟨bad,bound,ok⟩ := sample n P
  obtain ⟨lost,small,hit⟩ := pullback (injective n b h) bad
  refine ⟨lost,small.trans ?_,fun d len out => ok _ (fun mem => out (hit d len mem))⟩
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos n)
  rw [← Nat.pow_add,Nat.add_comm _ n,width]
  exact bound

/-- One common width suffices for all fold replies. The largest target
domain has half as many points as the top layer. -/
def foldExtra (n b h : Nat) := h + (b+3) - 2*n

theorem fold_width (n b h : Nat) :
    n + (2*n + foldExtra n b h) = max (3*n) (n + (h+(b+3))) := by
  unfold foldExtra
  omega

theorem fold_replies (D : Layers K b h) (n : Nat) {j : Nat} (lt : j < h)
    (f : Position b (j+1) → K) {read : Bits → K}
    (inj : InjectsAt (n + (2*n + foldExtra n b h)) read) :
    ∃ bad : List Bits, bad.length ≤ 2^(2*n + foldExtra n b h) ∧
      ∀ d : Bits, d.length = n + (2*n + foldExtra n b h) → d ∉ bad →
        (D.project j lt).Supports f (quarter b j) (degree b j) (read d) := by
  obtain ⟨bad,bound,ok⟩ := few D lt f
  obtain ⟨lost,small,hit⟩ := pullback inj bad
  refine ⟨lost,small.trans (bound.trans ?_),fun d len out => ok _ (fun mem => out (hit d len mem))⟩
  have size : Fintype.card (Position b j) = 2^(j+(b+3)) := by simp [Position]
  rw [size]
  exact Nat.pow_lt_pow_right (by decide) (show j+(b+3) < 2*n + foldExtra n b h from
    by unfold foldExtra; omega)

variable (D : Layers K b h) (w : Tables K b) (z : Nat → K)

theorem detect (n : Nat) (safe : Safe D w z)
    (last : w 0 ∈ rs (D.points 0) (degree b 0)) :
    ∃ bad : Finset (Queries n b h), bad.card * 2^n ≤ 2^bits n b h ∧
      ∀ q ∉ bad, (∀ i, GoodPath D w z (q i)) →
        ∃ v ∈ rs (D.points h) (degree b h), ∀ i, GoodPath D w z i → w h i = v i := by
  obtain ⟨bad,bound,ok⟩ := sample n (GoodPath D w z)
  exact ⟨bad,bound,fun q out pass => recover D w z safe last (ok q out pass)⟩

/-- An honestly folded codeword passes every possible path and terminal check. -/
theorem complete (code : w h ∈ rs (D.points h) (degree b h))
    (folded : ∀ j (lt : j < h), (D.project j lt).fold (w (j+1)) (z j) = w j) :
    w 0 ∈ rs (D.points 0) (degree b 0) ∧ ∀ i, GoodPath D w z i := by
  have codes (j : Nat) (le : j ≤ h) : w j ∈ rs (D.points j) (degree b j) := by
    induction le using Nat.decreasingInduction with
    | self => exact code
    | of_succ j lt ih =>
      rw [degree_succ] at ih
      rw [← folded j lt]
      exact (D.project j lt).complete ih _
  have paths (j : Nat) (le : j ≤ h) (i : Position b j) : path D w z j le i := by
    induction j with
    | zero => trivial
    | succ j ih => exact ⟨congrFun (folded j le) _,ih (Nat.le_of_succ_le le) _⟩
  exact ⟨codes 0 (Nat.zero_le h),paths h (le_refl h)⟩

end Uxn.ZK.Proof.Universal.FriSupport

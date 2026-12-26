import ZKVM.Proof.Universal.Interleave
import ZKVM.Proof.Universal.FriSupport
import ZKVM.Proof.Proximity.Bits

/-! Interleaving at the bit-oracle interface. Every weight is an
independent full-width field element. The challenge is drawn after the
last column commitment, before the first scalar fold. -/
namespace Uxn.ZK.Proof.Universal.Interleave
open Proximity FriSupport
variable (f : Binary) {n b h k : Nat}

def weights (k : Nat) (d : Bits) : Fin k → f.K :=
  let a := d.toArray
  fun i => f.encode fun j => a[f.width*i.val + j.val]?.getD false

theorem injective (k : Nat) : InjectsAt (f.width*k) (weights f k) := by
  intro d e hd he eq
  apply List.ext_get (hd.trans he.symm)
  intro i hi hj
  have pos : 0 < f.width := by
    by_contra! bad
    rw [show f.width = 0 by omega,zero_mul] at hd
    omega
  have within : i / f.width < k :=
    (Nat.div_lt_iff_lt_mul pos).mpr (by rw [Nat.mul_comm]; exact hi.trans_eq hd)
  have hit := congrFun (f.encode.injective (congrFun eq ⟨_,within⟩)) ⟨_,Nat.mod_lt i pos⟩
  simp only [Nat.div_add_mod,List.getElem?_toArray,List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hj,Option.getD_some] at hit
  exact hit

def extra (n k : Nat) := f.width*k - 3*n

theorem width (fits : 3*n ≤ f.width*k) : n + (2*n + extra f n k) = f.width*k := by
  unfold extra
  omega

variable {I : Type} [Fintype I] {C : Space I f.K} {r : Nat}

theorem replies (sep : Separated C (3*r)) (mask : I → f.K) (col : Fin k → I → f.K)
    (fits : 3*n ≤ f.width*k) (room : k * (Fintype.card I+1) * 2^n ≤ 2^f.width) :
    ∃ bad : List Bits, bad.length ≤ 2^(2*n + extra f n k) ∧
      ∀ d : Bits, d.length = f.width*k → d ∉ bad → Safe C r mask col (weights f k d) := by
  obtain ⟨bad,small,ok⟩ := exceptions sep mask col (Function.injective_id (α := f.K))
  obtain ⟨lost,size,hit⟩ := pullback (injective f k) bad
  refine ⟨lost,size.trans ?_,fun d len out => ok _ (fun mem => out (hit d len mem))⟩
  rw [Fintype.card_fun,Fintype.card_fin,f.card,← Nat.pow_mul] at small
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos n)
  rw [← Nat.pow_add,Nat.add_comm _ n,width f fits]
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos f.width)
  calc
    _ = bad.card * 2^f.width * 2^n := Nat.mul_right_comm ..
    _ ≤ 2^(f.width*k) * (k * (Fintype.card I + 1)) * 2^n := Nat.mul_le_mul_right _ small
    _ ≤ _ := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ room

variable {K J : Type} [Field K] [Fintype J]

/-- The same accepted positions certify every base, auxiliary and
quotient column. A verifier needs only one scalar FRI path per sample. -/
theorem recover {space : Space I K} {mask : I → K} {col : J → I → K}
    {w : J → K} {v : I → K} {P : I → Prop}
    (safe : Safe space r mask col w) (mem : v ∈ space)
    (small : (failures P).card ≤ r)
    (match_ : ∀ i, P i → mix mask col w i = v i) :
    ∀ j i, P i → col j i = correct space r (col j) i := by
  classical
  have close : distance (mix mask col w) v ≤ r := by
    refine le_trans (Finset.card_le_card ?_) small
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun good => mem_misses.mp hi (match_ _ good)⟩
  exact fun j i yes => safe j v mem close i (match_ i yes)

end Uxn.ZK.Proof.Universal.Interleave

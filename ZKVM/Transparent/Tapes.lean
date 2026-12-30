import ZKVM.Transparent.Budget

/-! The proof bits of different requests occupy disjoint coordinates.
Exchanging precisely these coordinates with a fresh rectangular array
preserves counting measure, including for odd total tape lengths. -/
namespace Uxn.ZK.Transparent
open Proof.Oracles
open Proof.Proximity (VectorBits)
open Proof.Uniform (Lens coordinates tape tally Gap)
open Code (bits)
open Finset

abbrev Rows (t v : Nat) := Fin t → VectorBits v

variable {B t v m n q : Nat}

def address (B : Nat) (a : Fin B × Fin v) := (2*a.2.val+1)*B + a.1.val

private theorem distinct (B v : Nat) :
    Function.Injective (address (v := v) B) := by
  rintro ⟨i,j⟩ ⟨i',j'⟩ eq
  simp only [address] at eq
  have first := congrArg (· % B) eq
  rw [Nat.mul_comm _ B,Nat.mul_comm _ B,Nat.mul_add_mod,Nat.mul_add_mod,
    Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt i'.isLt] at first
  rw [first] at eq
  have second := Nat.mul_right_cancel (show 0 < B by omega) (Nat.add_right_cancel eq)
  exact Prod.ext (Fin.ext first) (Fin.ext (by dsimp only; omega))

def room (B v : Nat) := (2*v+1)*B+B

private theorem fits (h : room B v ≤ m) (a : Fin B × Fin v) : address B a < m := by
  apply lt_of_lt_of_le _ h
  exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right B (by omega)) a.1.isLt

noncomputable def proofs (h : room B v ≤ m) : Lens (VectorBits m) (Rows B v) :=
  (coordinates _ (distinct B v) (fits h)).map (Equiv.curry _ _ _)

private theorem unchanged (h : room B v ≤ m) (x : VectorBits m) (r : Rows B v)
    (ht : t < B) :
    (column B t (tape ((proofs h).put x r))).1 = (column B t (tape x)).1 := by
  funext i
  exact Proof.Uniform.unchanged _ (distinct B v) (fits h) x (Equiv.curry _ _ _ |>.symm r) (j := (2*i)*B+t) (by
    rintro ⟨a,b⟩ eq
    simp only [address] at eq
    have first := congrArg (· % B) eq
    rw [Nat.mul_comm _ B,Nat.mul_comm _ B,Nat.mul_add_mod,Nat.mul_add_mod,
      Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt ht] at first
    rw [first] at eq
    have := Nat.mul_right_cancel (show 0 < B by omega) (Nat.add_right_cancel eq)
    omega)

def takeRows (r : Rows (t+1) v) : Rows t v := fun i => r i.castSucc

def Law (F : Party) (n B v q : Nat) :=
  ∀ r s, (bits ((r,s) : Run × ByteArray)).length ≤ B →
    (∀ p, Calls q (F n r p)) ∧ ∀ a b : Coins, (∀ i < v, a i = b i) → F n r a = F n r b

noncomputable def rolls (A : Cost.PPT) (B : Nat) (F : Run → Coins → Client (Option Bits))
    (c : Coins) {v : Nat} : (t : Nat) → Rows t v → Bits → Client (Option Bool)
  | 0, _, _ => .done none
  | t+1, r, x =>
    (exec (adversary A.machine) .readOnly B x (column B t c).1).bind fun msg =>
      respond F (tape (r (Fin.last t))) (rolls A B F c t (takeRows r)) (request B msg)

variable (A : Cost.PPT) {F : Party}

theorem exchange (law : Law F n B v q) (h : room B v ≤ m)
    (z : VectorBits m) (r : Rows B v) (le : t ≤ B) (x : Bits) :
    play A B (F n) (tape ((proofs h).put z r)) t x =
      rolls A B (F n) (tape z) t (fun i => r (i.castLE le)) x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [play,rolls,unchanged h z r le]
    apply congrArg (Tree.bind _)
    funext msg
    cases request B msg with
    | stop => rfl
    | ask run saved small =>
      simp only [respond]
      rw [(law run saved small).2 _ (tape (r ((Fin.last t).castLE le))) (by
        intro i hi
        have e := congrFun (congrFun ((proofs h).get_put z r) ⟨t,le⟩) ⟨i,hi⟩
        simp only [tape,dif_pos hi]
        exact e)]
      apply congrArg (Tree.bind _)
      funext a
      cases a with
      | none => rfl
      | some => exact ih (by omega) _

theorem count_rows (law : Law F n B v q) (h : room B v ≤ m)
    (x : Bits) (score : Client (Option Bool) → Nat) :
    Fintype.card (Rows B v) * tally m (fun c => score (play A B (F n) c B x)) =
      tally m (fun c => ∑ r : Rows B v, score (rolls A B (F n) c B r x)) := by
  have eq := Equiv.sum_comp (proofs h).swap
    (fun p => score (play A B (F n) (tape p.1) B x))
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at eq
  simp only [Lens.swap,Equiv.coe_fn_mk,exchange A law h _ _ (le_refl B)] at eq
  have id (i : Fin B) : i.castLE (le_refl B) = i := rfl
  simpa only [id,tally,sum_const,card_univ,smul_eq_mul,← Finset.mul_sum] using eq.symm

end Uxn.ZK.Transparent

import ZKVM.Proof.Universal.Adjacent.Select

/-!
Rows are numbered little endian. An increment with its first zero at i
flips exactly the lowest i+1 bits. The all-ones row admits no increment.
Slot zero is reserved for gates that use only the current row.
-/
namespace Uxn.ZK.Proof.Universal.Adjacent
open Geometry Proximity
variable {h : Nat}

def row (h : Nat) (n : Fin (2^h)) : Row h := fun i => n.val.testBit i.val

def index (a : Row h) : Fin (2^h) :=
  ((BitVec.ofBoolListLE (List.ofFn a)).cast List.length_ofFn).toFin

@[simp] theorem row_index (a : Row h) : row h (index a) = a := by
  funext i
  change (BitVec.ofBoolListLE (List.ofFn a)).getLsbD i.val = a i
  simp only [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn,
    dif_pos i.isLt,Option.getD_some]

theorem row_injective (h : Nat) : Function.Injective (row h) := by
  intro n m eq
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases ok : i < h
  · exact congrFun eq ⟨i,ok⟩
  · have bound : 2^h ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (n.isLt.trans_le bound),
      Nat.testBit_lt_two_pow (m.isLt.trans_le bound)]

@[simp] theorem index_row (n : Fin (2^h)) : index (row h n) = n :=
  row_injective h (row_index _)

def order (h : Nat) : Fin (2^h) ≃ Row h :=
  ⟨row h,index,index_row,row_index⟩

def slots (h : Nat) (s : Fin (h+1)) : Row h := fun j => decide (j.val < s.val)

theorem source_zero (c : Nat) (a : Row h) : (grid c (slots h)).source 0 a = a := by
  funext j
  change xor (a j) (decide (j.val < 0)) = a j
  simp

def Turns (n i : Nat) := n.testBit i = false ∧ ∀ j < i, n.testBit j = true

theorem match_iff (n : Fin (2^h)) (i : Fin h) :
    Match (i.val+1) (slots h i.castSucc) (row h n) ↔ Turns n.val i.val := by
  constructor
  · intro ok
    exact ⟨by simpa [row,slots] using ok i (Nat.lt_succ_self _),fun j lt => by
      simpa [row,slots,lt] using ok ⟨j,lt.trans i.isLt⟩ (Nat.lt_succ_of_lt lt)⟩
  · rintro ⟨top,below⟩ j lt
    simp only [row,slots,Fin.val_castSucc]
    by_cases eq : j.val = i.val
    · simp [eq,top]
    · have low : j.val < i.val := by omega
      rw [below _ low,decide_eq_true low]

theorem exists_turn (n : Fin (2^h)) (inside : n.val+1 < 2^h) :
    ∃ i : Fin h, Turns n.val i.val := by
  have missing : ∃ i, i < h ∧ n.val.testBit i = false := by
    by_contra no
    have full : n.val = 2^h-1 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_two_pow_sub_one]
      by_cases ok : i < h
      · have nz : n.val.testBit i ≠ false := fun z => no ⟨i,ok,z⟩
        simp [ok,nz]
      · have upper := n.isLt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : h ≤ i))
        simp [ok,Nat.testBit_lt_two_pow upper]
    omega
  obtain ⟨small,off⟩ := Nat.find_spec missing
  refine ⟨⟨Nat.find missing,small⟩,off,?_⟩
  intro j lt
  exact Bool.eq_true_of_not_eq_false fun z => Nat.find_min missing lt ⟨lt.trans small,z⟩

theorem Turns.inside {n : Fin (2^h)} {i : Fin h} (turn : Turns n.val i.val) :
    n.val + 1 < 2^h := by
  by_contra end_
  have eq : n.val = 2^h-1 := by omega
  have := turn.1
  rw [eq,Nat.testBit_two_pow_sub_one,decide_eq_true i.isLt] at this
  contradiction

private theorem increment {n i : Nat} (turn : Turns n i) (j : Nat) :
    (n+1).testBit j = xor (n.testBit j) (decide (j < i+1)) := by
  induction i generalizing n j with
  | zero =>
    have low := turn.1
    rw [Nat.testBit_zero,decide_eq_false_iff_not] at low
    cases j with
    | zero =>
      have : (n+1) % 2 = 1 := by omega
      simp [Nat.testBit_zero,this,low]
    | succ j =>
      have : (n+1)/2 = n/2 := by omega
      simp [Nat.testBit_add_one,this]
  | succ i ih =>
    have low := turn.2 0 (Nat.zero_lt_succ _)
    rw [Nat.testBit_zero,decide_eq_true_eq] at low
    cases j with
    | zero =>
      have next : (n+1) % 2 = 0 := by omega
      simp [Nat.testBit_zero,next,low]
    | succ j =>
      have next : (n+1)/2 = n/2+1 := by omega
      have top : Turns (n/2) i := by
        refine ⟨by simpa only [Nat.testBit_add_one] using turn.1,fun k lt => ?_⟩
        exact (Nat.testBit_add_one _ _).symm.trans (turn.2 (k+1) (Nat.succ_lt_succ lt))
      simp only [Nat.testBit_add_one,next,Nat.succ_lt_succ_iff]
      exact ih top j

theorem source_next (c : Nat) (n : Fin (2^h)) (i : Fin h) (turn : Turns n.val i.val) :
    (grid c (slots h)).source i.succ (row h n) = row h ⟨n.val+1,turn.inside⟩ := by
  funext j
  exact (increment turn j.val).symm

end Uxn.ZK.Proof.Universal.Adjacent

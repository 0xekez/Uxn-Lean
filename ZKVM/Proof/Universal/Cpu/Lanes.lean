import ZKVM.Proof.Universal.Cpu.StackDegree

import Mathlib.Tactic.FinCases

namespace Uxn.ZK.Proof.Universal.Cpu.Lanes
open Air Polynomial
variable {R S : Type} {n m d : Nat}

def cat (x : Lane R n) (y : Lane R m) : Lane R (n+m) := fun i =>
  if h : i.val < m then y ⟨i.val,h⟩ else x ⟨i.val-m,by omega⟩

def low (x : Lane R 16) : Lane R 8 := fun i => x ⟨i.val,by omega⟩
def high (x : Lane R 16) : Lane R 8 := fun i => x ⟨8+i.val,by omega⟩

def extended [Zero R] (x : Lane R 8) : Lane R 16 := cat (n := 8) (fun _ => 0) x
def signed (x : Lane R 8) : Lane R 16 := cat (n := 8) (fun _ => x 7) x

def ram [Zero R] (x : Lane R 16) : Lane R 17 := cat (n := 1) (fun _ => 0) x
def port [Zero R] [One R] (x : Lane R 8) : Lane R 17 := cat (bits R 258#9) x
def bank [Zero R] [One R] (ret : R) (x : Lane R 8) : Lane R 17 :=
  cat (n := 9) (fun i => if i.val = 0 then ret else bits R 256#9 i) x

theorem cat_bits [Zero R] [One R] (x : BitVec n) (y : BitVec m) :
    cat (bits R x) (bits R y) = bits R (x ++ y) := by
  funext i
  simp only [cat,bits,BitVec.getLsbD_append]
  split <;> rfl

theorem little (x y : Byte) : Input.little x y = x ++ y := by
  rw [Input.little,BitVec.or_comm,BitVec.append_def,BitVec.shiftLeftZeroExtend_eq]
  rfl

theorem low_bits [Zero R] [One R] (x : Word) : low (bits R x) = bits R (x.setWidth 8) := by
  funext i
  simp only [low,bits,BitVec.getLsbD_setWidth,decide_eq_true i.isLt,Bool.true_and]

theorem high_bits [Zero R] [One R] (x : Word) :
    high (bits R x) = bits R ((x >>> 8).setWidth 8) := by
  funext i
  simp only [high,bits,BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight,
    decide_eq_true i.isLt,Bool.true_and]

theorem extended_bits [Zero R] [One R] (x : Byte) :
    extended (bits R x) = bits R (x.setWidth 16) := by
  funext i
  simp only [extended,cat,bits,BitVec.getLsbD_setWidth,decide_eq_true i.isLt,Bool.true_and]
  split
  · rfl
  · rename_i h
    rw [BitVec.getLsbD_of_ge _ _ (le_of_not_gt h)]
    rfl

theorem signed_bits [Zero R] [One R] (x : Byte) :
    signed (bits R x) = bits R (x.signExtend 16) := by
  funext i
  simp only [signed,cat,bits,BitVec.getLsbD_signExtend,BitVec.msb_eq_getLsbD_last,
    decide_eq_true i.isLt,Bool.true_and]
  split <;> rfl

private theorem tag (t : BitVec 9) (x : Byte) :
    (t ++ x).toNat = t.toNat * 256 + x.toNat := by
  rw [BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt x.isLt,Nat.shiftLeft_eq]

theorem ram_bits [Zero R] [One R] (x : Word) :
    ram (bits R x) = bits R (BitVec.ofNat 17 (Loc.ram x).code) := by
  unfold ram
  rw [← bits_zero,cat_bits]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt x.isLt,Nat.shiftLeft_eq]
  simp only [Loc.code,BitVec.toNat_ofNat]
  omega

theorem port_bits [Zero R] [One R] (x : Byte) :
    port (bits R x) = bits R (BitVec.ofNat 17 (Loc.port x).code) := by
  rw [port,cat_bits]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [tag,show (258#9).toNat = 258 by rfl,BitVec.toNat_ofNat,Loc.code]
  omega

theorem bank_bits [Zero R] [One R] (ret : Bool) (x : Byte) :
    bank (liftBit ret) (bits R x) = bits R (BitVec.ofNat 17 (stack ret x).code) := by
  let t := if ret then 257#9 else 256#9
  have h : (fun i : Fin 9 => if i.val = 0 then liftBit (R := R) ret else bits R 256#9 i) =
      bits R t := by
    funext i
    unfold t
    cases ret <;> fin_cases i <;> rfl
  rw [bank,h,cat_bits]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [tag,BitVec.toNat_ofNat]
  unfold stack t
  cases ret
  · change 256 * 256 + x.toNat = (65536 + x.toNat) % 2^17
    omega
  · change 257 * 256 + x.toNat = (65792 + x.toNat) % 2^17
    omega

theorem map_cat (g : R → S) (x : Lane R n) (y : Lane R m) :
    g ∘ cat x y = cat (g ∘ x) (g ∘ y) := by
  funext i
  unfold Function.comp cat
  split <;> rfl

theorem cat_degree [CommRing R] {x : Lane R[X] n} {y : Lane R[X] m}
    (hx : Bounded d x) (hy : Bounded d y) : Bounded d (cat x y) := by
  intro i
  unfold cat
  split
  · exact hy _
  · exact hx _

end Uxn.ZK.Proof.Universal.Cpu.Lanes

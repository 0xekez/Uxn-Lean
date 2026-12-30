import ZKVM.Transparent.Interactions

/-! A single polynomial dominating the private expansion and all transcript
queries on well-formed messages the observer can actually present. -/
namespace Uxn.ZK.Transparent.Expanded
open Proof.Universal
open Proof.Universal.Geometry
open Proof.Compute (Poly)
open Queries (rounds price count budget)
open Code (bits)

def leaves (A : Cost.PPT) (d n : Nat) := (n+bound A n+2)^d*16

def extra (m : Nat) := 32768*m + (32768*m)*(4096*m) + (12*m+4)*(4*m) + (12*m+4)

def layer (m r : Nat) := r*32*(3*m) + (m+(2*m+extra m))

def total (m r : Nat) := 2^30*m^2*r + (12*m+5)*layer m r

variable {m r j n h : Nat}

theorem price_le (nm : n ≤ m) (rows : 2^h ≤ r) {e d : Nat} (depth : d ≤ h+4)
    (allowed : e ≤ extra m) : price n d e ≤ layer m r := by
  have nodes : Proof.RO.Merkle.nodeCount d ≤ r*32 := by
    have lim := (Proof.RO.Merkle.count_eq d).le.trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show d+1 ≤ h+5 by omega))
    rw [Nat.pow_add] at lim
    omega
  exact Nat.add_le_add (Nat.mul_le_mul nodes (by omega)) (by omega)

theorem rounds_le (nm : n ≤ m) (hm : h ≤ 12*m) (rows : 2^h ≤ r)
    (le : j ≤ h+1) : rounds n (h+1) j ≤ (j+1)*layer m r := by
  induction j with
  | zero =>
    rw [rounds,Nat.one_mul]
    have x := Nat.mul_le_mul (show h+1+(0+3) ≤ 12*m+4 by omega) (show 4*n ≤ 4*m by omega)
    apply price_le nm rows (by omega)
    unfold FriSupport.extra FriSupport.bits extra
    omega
  | succ j ih =>
    rw [rounds,Nat.succ_mul (j+1),Nat.add_comm ((j+1)*_)]
    apply Nat.add_le_add _ (ih (by omega))
    apply price_le nm rows (by omega)
    unfold FriSupport.foldExtra extra
    omega

theorem query_le (x : PublicInput) (y : PublicOutput)
    (size : n+x.logSteps+2 ≤ m) (rows : 2^Limits.depth n x ≤ r) :
    budget n x y ≤ (12*m+5)*layer m r := by
  obtain ⟨dep,k,f⟩ := dimensions n x y size
  have nm : n ≤ m := by omega
  let h := Limits.depth n x
  have a := price_le nm rows le_rfl
    (e := scalarExtra n (uxn.cap n x y) h) ((Nat.sub_le ..).trans (f.trans (by unfold extra; omega)))
  have mix := Nat.mul_le_mul f (show uxn.width n x y+14+(h+1)*2 ≤ 4096*m by unfold h; omega)
  have b := price_le nm rows le_rfl
    (e := mixExtra n (uxn.cap n x y) h (uxn.width n x y+14) (h+1))
    ((Nat.sub_le ..).trans (mix.trans (by unfold extra; omega)))
  have folds := rounds_le nm dep rows le_rfl
  apply (Nat.add_le_add a (Nat.add_le_add a (Nat.add_le_add b folds))).trans
  rw [show 12*m+5 = (12*m+2)+3 by omega]
  have := Nat.mul_le_mul_right (layer m r) (show Limits.depth n x+1+1 ≤ 12*m+2 by omega)
  rw [Nat.add_mul (12*m+2)]
  omega

def range (d n B : Nat) := total (n+B+2) ((n+B+2)^d)

theorem sized (d : Nat) (grid : ∀ n x, 2^Limits.depth n x ≤ (n+x.steps+2)^d)
    (n B : Nat) (a : Run) (s : ByteArray) (small : (bits (a,s)).length ≤ B) :
    length n a + budget n a.input a.output ≤ range d n B ∧
      2^(Limits.depth n a.input+4) ≤ (n+B+2)^d*16 := by
  rw [Proof.Privacy.run_length] at small
  have lt : a.input.logSteps < a.input.steps := Nat.lt_two_pow_self
  have size : n+a.input.logSteps+2 ≤ n+B+2 := by omega
  have rows := (grid n a.input).trans (Nat.pow_le_pow_left
    (show n+a.input.steps+2 ≤ n+B+2 by omega) d)
  refine ⟨Nat.add_le_add (tape_bound n a size rows) (query_le _ _ size rows),?_⟩
  rw [pow_add]
  exact Nat.mul_le_mul_right 16 rows

theorem poly (A : Cost.PPT) (d : Nat) :
    Poly id (fun n => range d n (bound A n)) := by
  have B : Poly id (bound A) := .power A.degree
  have m : Poly id (fun n => n+bound A n+2) := (Poly.base.add B).add (.const 2)
  have r := m.pow d
  unfold range total layer extra
  with_reducible
    repeat' first | assumption | apply Poly.const | apply Poly.add | apply Poly.mul | apply Poly.pow

end Uxn.ZK.Transparent.Expanded

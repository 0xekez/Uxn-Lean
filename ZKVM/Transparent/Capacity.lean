import ZKVM.Transparent.Cover
import ZKVM.Transparent.Concrete

/-! The binary counter is wide enough for every execution, including
very large argument tables. The numerical bounds below use considerably
smaller circuit-specific estimates than this uniform envelope. -/
namespace Uxn.ZK.Transparent.Expanded
open Proof.Universal
open Proof.Universal.Geometry
open Proof.Dimensions
open Proof.Proximity (required foldExtra)

/-- Number of bits queried to expand the private mask tape. -/
def drawCount (n : Nat) (x : PublicInput) (y : PublicOutput) :=
  let h := Limits.depth n x
  Circuit.tapeLength n (uxn.cap n x y) h (uxn.width n x y) 14 (h+1)

def length (n : Nat) (a : Run) := drawCount n a.input a.output

theorem seed_le (n : Nat) (a : Run) : 3*n ≤ length n a := by
  unfold length drawCount Circuit.tapeLength
  exact (Nat.le_mul_of_pos_left (3*n) (Nat.mul_pos (by decide) (Nat.two_pow_pos _))).trans
    (Nat.le_add_left ..)

theorem height_bound (n W : Nat) : height n W ≤ 12*(n+W+2) := by
  have h := Parameters.masking_le n
  have := Parameters.bits_le (4*n)
  have := Parameters.bits_le (2*Parameters.bits (4*n)+4)
  dsimp only [Parameters.maskBound] at h
  unfold height
  omega

theorem field_bound (n W : Nat) : fieldBits n W ≤ 32768*(n+W+2) := by
  have h := height_bound n W
  refine (Parameters.round_bound _).trans ?_
  have k := Parameters.bits_le (base n W+14+(height n W+1)*2)
  have g := Parameters.bits_le (gates n W)
  unfold required foldExtra cap Parameters.need
  unfold base at k ⊢
  unfold gates at g ⊢
  omega

theorem dimensions (n : Nat) (x : PublicInput) (y : PublicOutput) {m : Nat}
    (size : n+x.logSteps+2 ≤ m) :
    let h := Limits.depth n x
    h ≤ 12*m ∧ uxn.width n x y+14+(h+1)*2+2 ≤ 4096*m ∧
    (uxn.F n x y).width ≤ 32768*m := by
  have h := height_bound n x.logSteps
  have dep := depth_le (x := x) n le_rfl
  have cols : uxn.width n x y ≤ base n x.logSteps := base_le (x := x) n y le_rfl
  have f : (uxn.F n x y).width ≤ _ := (field_le (x := x) n y le_rfl).trans
    (field_bound n x.logSteps)
  unfold base at cols
  dsimp only
  omega

theorem tape_bound (n : Nat) (a : Run) {m r : Nat} (size : n+a.input.logSteps+2 ≤ m)
    (rows : 2^Limits.depth n a.input ≤ r) :
    length n a ≤ 2^30 * m^2 * r := by
  obtain ⟨_,k,f⟩ := dimensions n a.input a.output size
  let h := Limits.depth n a.input
  have columns : uxn.width n a.input a.output+14+(h+1)+2 ≤ 4096*m := by unfold h; omega
  have main := Nat.mul_le_mul (Nat.mul_le_mul columns rows) f
  have salts : 3*2^(h+4)*(3*n) ≤ 3*(r*16)*(3*(m*m)) := by
    rw [Nat.pow_add]
    have := Nat.le_mul_of_pos_left m (by omega : 0 < m)
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ rows)) (by omega)
  apply (Nat.add_le_add main salts).trans
  rw [Nat.pow_two]
  calc
    _ = (4096*32768+3*16*3) * (m*m) * r := by
      rw [Nat.add_mul,Nat.add_mul]
      congr 1 <;> ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

theorem capacity (n : Nat) (a : Run) : length n a ≤ 2^width n a.input.logSteps := by
  let m := n+a.input.logSteps+2
  let h := Limits.depth n a.input
  have hp : h ≤ 12*m := (dimensions n a.input a.output le_rfl).1
  refine (tape_bound n a le_rfl le_rfl).trans ?_
  apply (Nat.mul_le_mul_right (2^h)
    (Nat.mul_le_mul_left (2^30) (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := m)).le 2))).trans
  rw [← pow_mul,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold width; unfold m at *; omega)

theorem length128 {A : Cost.PPT} (d : A.degree ≤ 6) (a : Run) (s : ByteArray)
    (small : (Code.bits (a,s)).length ≤ bound A 128) : length 128 a ≤ 2^69 := by
  rw [Proof.Privacy.run_length] at small
  have := small.trans (Queries.turns d)
  have step : a.input.logSteps ≤ 42 := by
    by_contra! big
    have lt := Nat.pow_le_pow_right (by decide : 0 < 2) (show 43 ≤ a.input.logSteps by omega)
    unfold PublicInput.steps at this
    omega
  have h := Queries.height128 (x := a.input) (by omega) step
  have b : uxn.width 128 a.input a.output ≤ 3000 :=
    (base_le (x := a.input) 128 a.output step).trans (by decide)
  have f : (uxn.F 128 a.input a.output).width ≤ 512 :=
    (field_le (x := a.input) 128 a.output step).trans (by decide)
  have r := Nat.pow_le_pow_right (by decide : 0 < 2) h
  have e := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show Limits.depth 128 a.input+4 ≤ 51 by omega)
  have cols : uxn.width 128 a.input a.output + 14 + (Limits.depth 128 a.input+1) + 2 ≤ 3100 := by omega
  refine (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul cols r) f)
    (Nat.mul_le_mul_right (3*128) (Nat.mul_le_mul_left 3 e))).trans ?_
  decide

end Uxn.ZK.Transparent.Expanded

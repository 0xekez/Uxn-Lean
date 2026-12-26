import ZKVM.Proof.Universal.ArgumentOrder
import ZKVM.Proof.Universal.Parameters

/-! Size one grid for CPU, memory, writes and the public argument
lookup. The actual number of argument cells, not a square grid, sets
the extra height. The square bound is used only for the privacy game. -/
namespace Uxn.ZK.Proof.Universal.Limits
open Geometry Parameters

def depth (n : Nat) (x : PublicInput) :=
  max (height n x) (bits (Arguments.table x).length)

theorem schedule (n : Nat) {x : PublicInput} (ok : x.rom.size ≤ 0xff00) :
    bootClockBits x ≤ depth n x := le_max_of_le_left (Parameters.boot n ok)

theorem cells (n : Nat) (x : PublicInput) : (Arguments.table x).length ≤ 2^depth n x :=
  (fits _).trans (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right ..))

theorem masked (n : Nat) (x : PublicInput) :
    4*n*(depth n x+1+1) ≤ 2^depth n x :=
  room n ((le_max_right ..).trans (le_max_left ..))

theorem small : Size.Poly (fun n x _ => depth n x) := by
  apply polynomial.sup
  apply ((Size.Poly.const 2).mul Size.Poly.base).mono
  intro n x _
  apply least _ _ (by unfold Logic.Processor.size; omega)
  apply (Arguments.size x).trans
  rw [PublicInput.steps,← pow_add]
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  unfold Logic.Processor.size
  omega

theorem grid_bound (n : Nat) (x : PublicInput) :
    2^depth n x ≤ 2*(65536+16*x.steps) + 2*(4*n+1)*(2*(2*(4*n+1)+5)) +
      2*((Arguments.table x).length+1) :=
  rows_max (Parameters.rows n x) (round_bound _)

theorem padded : ∃ d : Nat, ∀ n x, 2^depth n x ≤ (n+x.steps+2)^d := by
  let scale (i : Nat × PublicInput) := i.1+i.2.steps
  have base : Compute.Poly scale scale := .base
  have n : Compute.Poly scale Prod.fst := base.mono (fun _ => Nat.le_add_right ..)
  have t : Compute.Poly scale (fun i => i.2.steps) := base.mono (fun _ => Nat.le_add_left ..)
  have two : Compute.Poly scale (fun _ => 2) := .const 2
  have chunk := ((Compute.Poly.const 4).mul n).add (.const 1)
  have all := ((two.mul ((.const 65536 : Compute.Poly scale _).add ((.const 16 : Compute.Poly scale _).mul t))).add
    ((two.mul chunk).mul (two.mul ((two.mul chunk).add (.const 5))))).add
      (two.mul ((t.mul t).add (.const 1)))
  obtain ⟨d,le⟩ := all
  refine ⟨d,fun n x => (grid_bound n x).trans (le_trans ?_ (le (n,x)))⟩
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Arguments.size x) 1)) _

def width (n : Nat) (x : PublicInput) (k d : Nat) :=
  max (need n (depth n x) k d) (2*x.logSteps+10)

def cap (n : Nat) (x : PublicInput) (k d : Nat) := (width n x k d + 1)/3

theorem wide (n : Nat) (x : PublicInput) (k d : Nat) :
    width n x k d ≤ (FieldAt (cap n x k d) (depth n x)).width := by
  refine le_trans ?_ (Proximity.capacity ..).1
  apply le_max_of_le_left
  unfold cap Proximity.foldExtra
  omega

theorem cap_poly {k d : Size.Quantity} (pk : Size.Poly k) (pd : Size.Poly d) :
    Size.Poly (fun n x y => cap n x (k n x y) (d n x y)) := by
  apply ((capacity_poly small pk pd).sup ((Size.Poly.const 10).add Size.Poly.base)).mono
  intro n x _
  dsimp only [cap,width,capacity,Logic.Processor.size]
  omega

theorem losses {n h k d c : Nat} (ok : need n h k d ≤ (FieldAt c h).width) :
    2^h + 2^h + 2^h ≤ 2^(2*n + scalarExtra n c h) := by
  have le : h+2 ≤ 2*n + scalarExtra n c h := by
    unfold need at ok
    unfold scalarExtra
    omega
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) le)
  rw [pow_add]
  omega

end Uxn.ZK.Proof.Universal.Limits

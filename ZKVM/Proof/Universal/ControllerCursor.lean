import ZKVM.Proof.Universal.ControllerAssemble
import ZKVM.Proof.Universal.Producer.Peripherals.Scan

/-! Restore argument cursors with one left-to-right pass. The cursor
state after the final physical row is defined as well, so the same
step proof covers all positions, including the last and the prefix. -/
namespace Uxn.ZK.Proof.Universal.Controller.Compact
open Cpu.Air Cpu.PageUnit Proximity Compute Arithmetic AdjacentAir Geometry

variable {x : PublicInput} {y : PublicOutput} {ts : List Sample} {h : Nat}

def frameAt (x : PublicInput) (ts : List Sample) (h j : Nat) :=
  (Film x ts)[(j-Padding.base x h)/16]?

def item (x : PublicInput) (ts : List Sample) (h : Nat) (a : Geometry.Row h) :=
  let i := Adjacent.index a
  record x (frameAt x ts h i.val) (enabled x i)

def state (x : PublicInput) (ts : List Sample) (h j : Nat) :=
  let cur := pointer (before (frameAt x ts h j))
  Compiler.pair (digits x.logSteps cur.1) (digits x.logSteps cur.2)

theorem state_width (x : PublicInput) (ts : List Sample) (h j : Nat) :
    (state x ts h j).length = 3*x.logSteps+1 := by
  simp only [state,Compiler.pair_length,digits_length]
  omega

variable (height : bootClockBits x ≤ h)
    (path : Console.Path x.args x.steps (Console.initial x) false ts y)

include path in
theorem state_zero (h : Nat) :
    state x ts h 0 = Compiler.pair (digits x.logSteps 0) (digits x.logSteps 0) := by
  simp only [state,frameAt,Nat.zero_sub,Nat.zero_div,Film.starts path]
  rfl

include path height in
private theorem following_at (i : Fin (2^h)) :
    before (frameAt x ts h (i.val+1)) =
      if enabled x i then following (frameAt x ts h i.val) else before (frameAt x ts h i.val) := by
  have a := aligned height
  have ord : (i.val+1-Padding.base x h)/16 = tick x i + if enabled x i then 1 else 0 := by
    unfold tick enabled Slots.slot
    simp only [decide_eq_true_eq]
    split <;> omega
  unfold frameAt
  rw [ord]
  cases enabled x i with
  | false => rfl
  | true => exact (Film.step path _).2.symm

private theorem equal_digits {d n m : Nat} (f : Binary)
    (eq : bits f.K (BitVec.ofNat d n) = bits f.K (BitVec.ofNat d m)) :
    digits d n = digits d m := by
  rw [physical,physical] at eq
  exact congrArg List.ofFn (funext fun j => lift_injective (R := f.K) (congrFun eq j))

include path height in
theorem state_next (i : Fin (2^h)) :
    let t := frameAt x ts h i.val
    let a := choice x t (enabled x i)
    let p := pointer (before t)
    state x ts h (i.val+1) = Compiler.pair
      (digits x.logSteps ((indices a).step p.1)) (digits x.logSteps ((offsets a).step p.2)) := by
  let t := frameAt x ts h i.val
  let en := enabled x i
  let f := FieldAt 0 h
  have link : (fill 0 h x t en).out.next =
      Link.encode f.K x.logSteps (before (frameAt x ts h (i.val+1))) := by
    rw [following_at height path]
    exact (fills 0 h (Film.step path (tick x i)).1 (tick_limit height i) en).2.1
  have motion := movement (d := x.logSteps) f x.args.isEmpty en (before t) (device t)
    (byte x t) (choice x t en)
  have e : (model f x.logSteps x.args.isEmpty en (before t) (device t) (byte x t)
      (choice x t en)).out.next =
      Link.encode f.K x.logSteps (before (frameAt x ts h (i.val+1))) := link
  dsimp only at motion
  rw [e] at motion
  obtain ⟨p,q,_⟩ := link_inputs (K := f.K) (d := x.logSteps)
    (before (frameAt x ts h (i.val+1)))
  exact congrArg₂ Compiler.pair (equal_digits f (p.symm.trans motion.1))
    (equal_digits f (q.symm.trans motion.2))

end Uxn.ZK.Proof.Universal.Controller.Compact

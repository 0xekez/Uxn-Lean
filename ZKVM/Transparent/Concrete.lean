import ZKVM.Transparent.Soundness
import ZKVM.Transparent.Recount

/-! Upper bounds on the circuit dimensions for a given public clock width.
The argument lookup may need twice that many address bits. These local
bounds do not restrict the deadlines accepted by the prover. -/
namespace Uxn.ZK.Proof.Dimensions
open Universal Universal.Geometry Universal.Parameters

/-- The clock, masking budget, and argument lookup share a common grid. -/
def height (n W : Nat) := max (max 17 (W+5)) (max (masking n) (2*W))

def base (n W : Nat) := 2338 + 6*W + 4*height n W
def groups (n W : Nat) := height n W + 1
def mixed (n W : Nat) := base n W + 14 + groups n W * 2
def gates (n W : Nat) := 6088 + 38*W + 3*height n W

/-- Use the actual field selection formula, including binary tower rounding. -/
def cap (n W : Nat) :=
  (max (need n (height n W) (base n W+14) (gates n W)) (2*W+10) + 1)/3

def fieldBits (n W : Nat) := 2^bits (Proximity.required (cap n W) 0 (height n W+1+1))

variable {W : Nat} {x : PublicInput}

private theorem bits_mono {a b : Nat} (le : a ≤ b) : bits a ≤ bits b :=
  least _ _ (Nat.succ_pos _) (le.trans (fits b))

theorem depth_le (n : Nat) (addr : x.logSteps ≤ W) : Limits.depth n x ≤ height n W := by
  apply max_le
  · unfold Parameters.height clock height
    omega
  · apply least _ _ (by unfold height; omega)
    refine (Arguments.size x).trans ?_
    rw [PublicInput.steps,← pow_add]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by unfold height; omega)

variable (n : Nat) (y : PublicOutput) (addr : x.logSteps ≤ W)
include addr

theorem base_le : uxn.width n x y ≤ base n W := by
  change AdjacentAir.Peripherals.width (Limits.depth n x) (Controller.Grid.width x) ≤ _
  rw [AdjacentAir.Peripherals.width_eq,Controller.Grid.size,base]
  have := depth_le n addr
  omega

theorem gate_budget : uxn.gates n x y ≤ gates n W := by
  change 5842 + 38*x.logSteps + 246 + 3*Limits.depth n x ≤ _
  have := depth_le n addr
  unfold gates
  omega

theorem cap_le : uxn.cap n x y ≤ cap n W := by
  rw [Processor.cap,Limits.cap,Limits.width,cap,need,need]
  have h := depth_le n addr
  have k := base_le n y addr
  have cols := bits_mono (show uxn.width n x y + 14 + (Limits.depth n x+1)*2 ≤
    base n W + 14 + (height n W+1)*2 by omega)
  have gs := bits_mono (gate_budget n y addr)
  omega

theorem field_le : (uxn.F n x y).width ≤ fieldBits n W := by
  rw [Processor.F,FieldAt,Proximity.field,Proximity.Binary.fitting_width,fieldBits]
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  apply bits_mono
  have := cap_le n y addr
  have := depth_le n addr
  unfold Proximity.required
  omega

/-- Bit payload of the vector of mixing coefficients. -/
theorem coefficient_bits :
    (uxn.F n x y).width * (uxn.width n x y + 14 + (Limits.depth n x+1)*2) ≤
      fieldBits n W * mixed n W := by
  apply Nat.mul_le_mul (field_le n y addr)
  have := base_le n y addr
  have := depth_le n addr
  unfold mixed groups
  omega

end Uxn.ZK.Proof.Dimensions

/-! Upper bounds for adaptive proof requests at security parameter 128. -/
namespace Uxn.ZK.Transparent
open Proof.Universal
open Proof.Dimensions (field_le coefficient_bits)
open Code (bits)

namespace Queries

open Proof.Universal.Arguments

private noncomputable def packets (steps : Nat) : Nat → Nat → List String → List Packet
  | 0, _, _ | _, _, [] => []
  | n+1, i, s::ss => chunk steps i ss.isEmpty s.toUTF8.data ++ packets steps n (i+1) ss

private theorem packets_eq (steps fuel i : Nat) (args : List String) :
    packets steps fuel i args =
      (List.ofFn fun j : Fin (min fuel args.length) =>
        chunk steps (i+j.val) (decide (args.length ≤ j.val+1))
          ((args[j.val]?.getD "").toUTF8.data)).flatten := by
  induction fuel generalizing i args with
  | zero => simp [packets]
  | succ n ih =>
    cases args with
    | nil => simp [packets]
    | cons s ss =>
      have last : decide (ss.length ≤ 0) = ss.isEmpty := by
        apply Bool.eq_iff_iff.mpr
        simp
      simp only [packets,ih,List.length_cons,Nat.succ_min_succ,List.ofFn_succ,List.flatten_cons,
        Fin.val_cast,Fin.val_zero,Fin.val_succ,List.getElem?_cons_zero,Option.getD_some,
        List.getElem?_cons_succ,Nat.succ_le_succ_iff,Nat.add_zero,last]
      simp only [Nat.add_assoc, Nat.add_comm 1]

private theorem table_eq (x : PublicInput) : packets x.steps x.steps 0 x.args = Arguments.table x := by
  simp only [packets_eq,Arguments.table,List.size_toArray,List.getElem?_toArray,Nat.zero_add,Fin.val_cast]

private theorem packet_size (steps fuel i : Nat) (args : List String) :
    (packets steps fuel i args).length ≤ (args.flatMap fun s => bits s.toUTF8).length := by
  induction fuel generalizing i args with
  | zero => simp [packets]
  | succ j ih =>
    cases args with
    | nil => simp [packets]
    | cons s ss =>
      rw [packets,List.length_append,Arguments.chunk,List.length_ofFn,
        List.flatMap_cons,List.length_append,Proof.Sources.array_size]
      exact Nat.add_le_add ((min_le_right ..).trans (by change s.toUTF8.size + 1 ≤ _; omega))
        (ih _ _)

theorem table_size (x : PublicInput) : (Arguments.table x).length ≤ (bits x).length := by
  rw [← table_eq]
  apply (packet_size ..).trans
  change _ ≤ ((bits x.rom ++ Code.listBits (fun s : String => bits s.toUTF8) x.args) ++
    bits x.logSteps).length
  simp only [Code.listBits,List.length_append]
  omega

theorem height128 {x : PublicInput} (input : (bits x).length ≤ 130^6)
    (step : x.logSteps ≤ 42) : Limits.depth 128 x ≤ 47 := by
  apply max_le
  · have mask : Parameters.masking 128 ≤ 47 := by decide
    unfold Parameters.height Parameters.clock
    omega
  · exact Parameters.least _ _ (by decide) ((table_size x).trans (input.trans (by decide)))

private theorem node_price {d e : Nat} (depth : d ≤ 51) (extra : e ≤ 2000000) :
    price 128 d e ≤ 2^61 := by
  have := (Proof.RO.Merkle.count_eq d).le.trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show d+1 ≤ 52 by omega))
  unfold price
  omega

private theorem rounds_bound {h : Nat} (height : h ≤ 48) (j : Nat) (le : j ≤ h) :
    rounds 128 h j ≤ (j+1)*2^61 := by
  induction j with
  | zero =>
    rw [rounds,zero_add,one_mul]
    exact node_price (by decide) (by unfold FriSupport.extra FriSupport.bits; omega)
  | succ j ih =>
    rw [rounds,Nat.succ_mul,add_comm ((j+1)*_)]
    exact Nat.add_le_add (node_price (by omega) (by unfold FriSupport.foldExtra; omega)) (ih (by omega))

theorem budget128 {x : PublicInput} (y : PublicOutput)
    (step : x.logSteps ≤ 42) (depth : Limits.depth 128 x ≤ 47) :
    budget 128 x y ≤ 2^67 := by
  have small : (uxn.F 128 x y).width ≤ 512 := (field_le 128 y step).trans (by decide)
  have mix : (uxn.F 128 x y).width * (uxn.width 128 x y + 14 + (Limits.depth 128 x+1)*2)
      ≤ 2000000 := (coefficient_bits 128 y step).trans (by decide)
  have a := node_price (d := Limits.depth 128 x + 4) (by omega)
    (e := scalarExtra 128 (uxn.cap 128 x y) (Limits.depth 128 x))
    ((Nat.sub_le ..).trans (small.trans (by decide)))
  have b := node_price (d := Limits.depth 128 x + 4) (by omega)
    (e := Geometry.mixExtra 128 (uxn.cap 128 x y) (Limits.depth 128 x) (uxn.width 128 x y + 14)
      (Limits.depth 128 x+1)) ((Nat.sub_le ..).trans mix)
  have c := rounds_bound (show Limits.depth 128 x+1 ≤ 48 by omega) _ le_rfl
  unfold budget count
  exact (Nat.add_le_add a (Nat.add_le_add a (Nat.add_le_add b c))).trans (by omega)

theorem turns {A : Cost.PPT} (d : A.degree ≤ 6) :
    bound A 128 ≤ 130^6 := Nat.pow_le_pow_right (by decide) d

theorem size128 {A : Cost.PPT} (d : A.degree ≤ 6) (r : Run) (s : ByteArray)
    (len : (bits (r,s)).length ≤ bound A 128) :
    budget 128 r.input r.output ≤ 2^67 ∧ 2^(Limits.depth 128 r.input+4) ≤ 2^51 := by
  rw [Proof.Privacy.run_length] at len
  have := len.trans (turns d)
  have step : r.input.logSteps ≤ 42 := by
    by_contra! big
    have lt := Nat.pow_le_pow_right (by decide : 0 < 2) (show 43 ≤ r.input.logSteps by omega)
    unfold PublicInput.steps at this
    omega
  have small := height128 (x := r.input) (by omega) step
  exact ⟨budget128 r.output step small,Nat.pow_le_pow_right (by decide) (by omega)⟩

end Queries

end Uxn.ZK.Transparent

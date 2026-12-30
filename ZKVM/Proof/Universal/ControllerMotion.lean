import ZKVM.Proof.FixedMachine.Register
import ZKVM.Proof.Universal.ControllerShrink

/-! The argument cursor changes by one, stays unchanged or resets
to zero. These updates use little-endian arithmetic on d-bit words,
never a unary counter of size 2^d. -/
namespace Uxn.ZK.Proof.Universal.Controller.Compact
open Cpu.Air Cpu.PageUnit Compute Proximity
variable {d : Nat}

inductive Motion where
  | clear
  | stay
  | inc

def Motion.step (s : Motion) (n : Nat) :=
  match s with
  | .clear => 0
  | .stay => n
  | .inc => n+1

def indices : Arm → Motion
  | .hold | .execute | .resume | .bypass | .invoke | .argument => .stay
  | .separator _ false => .inc
  | _ => .clear

def offsets : Arm → Motion
  | .hold | .execute | .resume | .bypass | .invoke => .stay
  | .argument => .inc
  | _ => .clear

theorem movement (f : Binary) (noArgs en : Bool) (s : Status) (a : Data) (b : Console.Cell)
    (arm : Arm) :
    let m := (model f d noArgs en s a b arm).out.next.phase.work
    m.index = bits f.K (BitVec.ofNat d ((indices arm).step (pointer s).1)) ∧
    m.offset = bits f.K (BitVec.ofNat d ((offsets arm).step (pointer s).2)) := by
  obtain ⟨i,j,_⟩ := link_inputs (K := f.K) (d := d) s
  have plus (n : Nat) : BitVec.ofNat d (n+1) = BitVec.ofNat d n + 1 := by
    rw [BitVec.ofNat_add]
    rfl
  have z : (zeros d : Lane f.K d) = bits f.K (BitVec.ofNat d 0) := bits_zero.symm
  cases arm
  case resetStart => cases noArgs <;> exact ⟨z,z⟩
  case separator _ last =>
    cases last
    · exact ⟨congrArg (bits f.K) (plus _).symm,z⟩
    · exact ⟨z,z⟩
  all_goals first
    | exact ⟨i,j⟩
    | exact ⟨z,z⟩
    | exact ⟨i,congrArg (bits f.K) (plus _).symm⟩

theorem carry_bit (n i : Nat) (lt : i < d) :
    BitVec.carry (i+1) (BitVec.ofNat d n) (1 : BitVec d) false =
      decide (∀ j : Fin (i+1), n.testBit j.val = true) := by
  induction i with
  | zero =>
    rw [BitVec.carry_succ,BitVec.getLsbD_ofNat]
    simp [Bool.atLeastTwo,lt]
  | succ i ih =>
    rw [BitVec.carry_succ,ih (by omega),BitVec.getLsbD_ofNat]
    have one : (1 : BitVec d).getLsbD (i+1) = false := by simp
    simp only [one,decide_eq_true lt,Bool.true_and,Bool.atLeastTwo,Bool.and_false,
      Bool.false_and,Bool.false_or,Bool.or_false]
    simp [Fin.forall_fin_succ',and_comm]

variable {I : Type} {u : Env I} {k n : I → Nat} {s : I → Motion}

theorem physical (f : Binary) (d n : Nat) :
    bits f.K (BitVec.ofNat d n) = liftBit ∘ Routing.bits d n := by
  funext i
  simp only [bits,BitVec.getLsbD_ofNat,Routing.bits,Function.comp_apply,decide_eq_true i.isLt,Bool.true_and]

theorem moves (fixed : Fixed u s) (v : Digits u k n) :
    Digits u k (fun i => (s i).step (n i)) := by
  let clear : Motion → Bool := fun | .clear => true | _ => false
  let inc : Motion → Bool := fun | .inc => true | _ => false
  refine ((fixed.bit clear).ite (Digits.zero v.size) ((fixed.bit inc).ite v.succ v)).congr ?_
  intro i
  dsimp only
  cases s i <;> rfl

theorem carries (v : Digits u k n) :
    Computes u (fun i => List.ofFn fun j : Fin (k i) =>
      BitVec.carry (j.val+1) (BitVec.ofNat (k i) (n i)) (1 : BitVec (k i)) false) := by
  refine ofFn v.size _ ?_
  intro J z g t access idx
  simp only [carry_bit _ _ (t _).isLt]
  refine idx.succ.all (fun i j => (n (g i)).testBit j.val) ?_
  intro L a m j more addr
  exact ((v.pull access).pull more).lookup
    (fun i => ⟨(j i).val,(j i).isLt.trans_le (t (m i)).isLt⟩) addr

end Uxn.ZK.Proof.Universal.Controller.Compact

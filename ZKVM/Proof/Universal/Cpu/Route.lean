import ZKVM.Proof.Universal.Cpu.Decode

/-! Relate the algebraic selectors to the UXN instruction decoder.
Only the five-bit dispatch is split, leaving mode bits symbolic. -/
namespace Uxn.ZK.Proof.Universal.Cpu.Decode
open Air

def code : Op → BitVec 5
  | .inc => 1 | .pop => 2 | .nip => 3 | .swp => 4 | .rot => 5 | .dup => 6 | .ovr => 7
  | .equ => 8 | .neq => 9 | .gth => 10 | .lth => 11
  | .jmp => 12 | .jcn => 13 | .jsr => 14 | .sth => 15
  | .ldz => 16 | .stz => 17 | .ldr => 18 | .str => 19 | .lda => 20 | .sta => 21
  | .dei => 22 | .deo => 23 | .add => 24 | .sub => 25 | .mul => 26 | .div => 27
  | .and => 28 | .ora => 29 | .eor => 30 | .sft => 31

theorem code_ne_zero (op : Op) : code op ≠ 0 := by cases op <;> decide

theorem code_injective : Function.Injective code := by
  let decodeOp := fun x : BitVec 5 => match Instruction.ofByte (x.setWidth 8) with
    | .normal op _ => some op
    | _ => none
  have dec (op : Op) : decodeOp (code op) = some op := by cases op <;> rfl
  intro a b eq
  apply Option.some.inj
  rw [← dec,← dec,eq]

def mode (b : Byte) : Mode := ⟨b.getLsbD 5,b.getLsbD 7,b.getLsbD 6⟩

def escape (x : BitVec 3) : Instruction :=
  if x.getLsbD 2 then .lit (x.getLsbD 0) (x.getLsbD 1)
  else match x.getLsbD 1,x.getLsbD 0 with
    | false,false => .brk
    | false,true => .jci
    | true,false => .jmi
    | true,true => .jsi

inductive Route where
  | ordinary : Op → Route
  | special : BitVec 3 → Route

def route (b : Byte) : Route :=
  match Instruction.ofByte b with
  | .normal op _ => .ordinary op
  | _ => .special (high b)

def Route.instruction (m : Mode) : Route → Instruction
  | .ordinary op => .normal op m
  | .special i => escape i

def Route.valid (b : Byte) : Route → Prop
  | .ordinary op => low b = code op
  | .special i => low b = 0 ∧ high b = i

private def Corresponds (b : Byte) (x : BitVec 5) : Instruction → Prop
  | .normal op m => x = code op ∧ m = mode b
  | i => x = 0 ∧ i = escape (high b)

set_option maxHeartbeats 400000 in
private theorem corresponds (b : Byte) : Corresponds b (low b) (Instruction.ofByte b) := by
  simp only [low,Instruction.ofByte]
  split
  · have upper_eq : escape (high b) =
        if b.getLsbD 7 then Instruction.lit (b.getLsbD 5) (b.getLsbD 6)
        else match b.getLsbD 6, b.getLsbD 5 with
        | false,false => .brk
        | false,true => .jci
        | true,false => .jmi
        | true,true => .jsi := by
      unfold escape high
      simp only [BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight]
      rfl
    have lo : b.setWidth 5 = 0 := BitVec.eq_of_toNat_eq (by assumption)
    cases hk : b.getLsbD 7 <;> cases hr : b.getLsbD 6 <;> cases hs : b.getLsbD 5 <;>
      rw [hk,hr,hs] at upper_eq <;> exact ⟨lo,upper_eq.symm⟩
  all_goals first
    | exact ⟨BitVec.eq_of_toNat_eq (by assumption),rfl⟩
    | have := (b.setWidth 5).isLt; omega

theorem dispatch (b : Byte) :
    (route b).valid b ∧ (route b).instruction (mode b) = Instruction.ofByte b := by
  have h := corresponds b
  unfold route
  cases e : Instruction.ofByte b <;> rw [e] at h
  case normal op m =>
    obtain ⟨lo,rfl⟩ := h
    exact ⟨lo,rfl⟩
  all_goals exact ⟨⟨h.1,rfl⟩,h.2.symm⟩

def select {R : Type} (w : Columns R) : Route → R
  | .ordinary op => primary w (code op)
  | .special i => secondary w i

theorem selector {R : Type} [Field R] (b : Byte) (w : Columns R)
    (ok : Vanish (residuals (bits R b) w)) (t : Route) [Decidable (route b = t)] :
    select w t = if route b = t then 1 else 0 := by
  obtain rfl := (correct b w).mp ok
  have h := (dispatch b).1
  generalize route b = r at *
  cases r <;> cases t <;>
    simp only [Route.valid,select,primary_honest,secondary_honest] at *
  · classical
    simp only [h,code_injective.eq_iff,Route.ordinary.injEq]
  · rename_i op i _
    simp only [h,code_ne_zero op,false_and,reduceCtorEq,if_false]
  · rename_i i op _
    simp only [h.1,Ne.symm (code_ne_zero op),reduceCtorEq,if_false]
  · simp [h]

end Uxn.ZK.Proof.Universal.Cpu.Decode

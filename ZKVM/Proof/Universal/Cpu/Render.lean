import ZKVM.Proof.Universal.Cpu.Plan

/-! Interpreting a checked layout on the input register file and the
thirteen old bytes. No other part of the store enters a CPU row. -/
namespace Uxn.ZK.Proof.Universal.Cpu
open Plan

structure Input where
  r : Regs
  old : Window
  ret : Bool
  keep : Bool

def inputs (r : Regs) (old : Window) : Input := ⟨r,old,(old 0).getLsbD 6,(old 0).getLsbD 7⟩

namespace Input

def advance (x : Byte) : Nat → Byte
  | 0 => x
  | i+1 => advance x i + 1

def retreat (x : Byte) : Nat → Byte
  | 0 => x
  | i+1 => retreat x i - 1

/-- A layout may move either pointer at most six bytes. Index zero
is the unchanged pointer. 'render_correct' checks the resulting
seven-entry tables against every instruction. -/
def idx (i : Nat) := Fin.ofNat 7 i
def plus (x : Byte) (i : Nat) := advance x (idx i).val
def minus (x : Byte) (i : Nat) := retreat x (idx i).val

def src (v : Input) := pointer v.r v.ret
def other (v : Input) := pointer v.r (!v.ret)
def base (v : Input) (p : Plan) := if v.keep then v.src else minus v.src p.pops

def little (hi lo : Byte) := lo.setWidth 16 ||| (hi.setWidth 16 <<< 8)

def word (v : Input) (a b : Word) : W → Word
  | .pc => v.r.pc
  | .pc1 => v.r.pc+1
  | .pc2 => v.r.pc+1+1
  | .pc3 => v.r.pc+1+1+1
  | .skip => v.r.pc+1+2
  | .rel => v.r.pc+1+(v.old 1).signExtend 16
  | .relNext => v.r.pc+1+(v.old 1).signExtend 16+1
  | .zeroNext => (v.old 1+1).setWidth 16
  | .absNext => little (v.old 2) (v.old 1)+1
  | .imm1 => v.r.pc+1+1+1 + (v.old 1 ++ v.old 2)
  | .imm2 => v.r.pc+1+1+1 + (v.old 2 ++ v.old 3)
  | .vector => v.r.vector
  | .name => v.r.name.getD 0
  | .length => v.r.length
  | .byte i => (v.old i).setWidth 16
  | .pair i j => v.old i ++ v.old j
  | .little i j => little (v.old i) (v.old j)
  | .alu k => k.apply a b
  | .zero => 0

def value (v : Input) (p : Plan) := v.word (v.word 0 0 p.a) (v.word 0 0 p.b)

def byte (v : Input) (p : Plan) : B → Byte
  | .old i => v.old i
  | .high x => (v.value p x >>> 8).setWidth 8
  | .low x => (v.value p x).setWidth 8
  | .constant x => x
  | .nextPort => v.old 1+1

def addr (v : Input) (p : Plan) : Address → Loc
  | .ram x => .ram (v.value p x)
  | .port x => .port (v.byte p x)
  | .pop i => stack v.ret (minus v.src i)
  | .push i => stack v.ret (plus (v.base p) i)
  | .other i => stack (!v.ret) (plus v.other i)

def calls (v : Input) (p : Plan) : List Call → Nat → List Access
  | [], _ => []
  | .read a :: cs,i => ⟨v.addr p a,v.old i,v.old i⟩ :: v.calls p cs (i+1)
  | .write a b :: cs,i => ⟨v.addr p a,v.old i,v.byte p b⟩ :: v.calls p cs (i+1)

def state (v : Input) (p : Plan) : Regs :=
  let u := plus (v.base p) (if p.cross then 0 else p.pushes)
  let t := plus v.other (if p.cross then p.pushes else 0)
  ⟨v.value p p.pc,if v.ret then t else u,if v.ret then u else t,v.value p p.vector,
    if p.setName then some (v.value p p.name) else v.r.name,v.value p p.length⟩

def retire (v : Input) (p : Plan) : Retire :=
  ⟨v.state p,p.brk,match p.out with
    | .none => []
    | .stdout x => [.stdout (UInt8.ofBitVec (v.byte p x))]
    | .stderr x => [.stderr (UInt8.ofBitVec (v.byte p x))]⟩

def render (v : Input) (p : Plan) := (v.calls p p.calls 1,v.retire p)

def transaction (v : Input) (p : Plan) :=
  prefixRead (.ram v.r.pc) (v.old 0) (v.old 0) (v.render p)

theorem calls_length (v : Input) (p : Plan) (xs : List Call) (i : Nat) :
    (v.calls p xs i).length = xs.length := by
  induction xs generalizing i with
  | nil => rfl
  | cons a xs ih => cases a <;> simp [calls,ih]

theorem bounds (v : Input) (s : Shape) :
    (v.transaction (build s)).1.length ≤ 13 ∧ (v.transaction (build s)).2.writes.length ≤ 1 := by
  unfold transaction prefixRead render
  dsimp only
  rw [List.length_cons,calls_length]
  constructor
  · cases s with
    | ordinary op mode => cases mode <;> cases op <;> decide
    | deo mode d => cases mode <;> cases d <;> decide
    | literal b | jcnTaken b | jci b => cases b <;> decide
    | _ => decide
  · simp only [retire]
    split <;> exact of_decide_eq_true rfl

end Input
end Uxn.ZK.Proof.Universal.Cpu

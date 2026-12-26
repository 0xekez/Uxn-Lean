import ZKVM.Proof.Universal.Cpu.MulDivDegree
import ZKVM.Proof.Universal.Cpu.Shift
import ZKVM.Proof.Universal.Cpu.Program

/-! One ALU shared by byte and word mode. The first pop is a, the
second is b. For SFT a is always the shift byte. Other than DIV the
opcode is needed only for output selection, after arithmetic. -/
namespace Uxn.ZK.Proof.Universal.Cpu.Alu
open Air Proximity Polynomial

inductive Kind where
  | inc | equ | neq | gth | lth | add | sub | mul | div | and | ora | eor | sft

def Kind.op : Kind → Op
  | .inc => .inc | .equ => .equ | .neq => .neq | .gth => .gth | .lth => .lth
  | .add => .add | .sub => .sub | .mul => .mul | .div => .div | .and => .and
  | .ora => .ora | .eor => .eor | .sft => .sft

def Kind.divide : Kind → Bool
  | .div => true
  | _ => false

def Kind.test : Kind → Bool
  | .equ | .neq | .gth | .lth => true
  | _ => false

def Kind.apply (a b : Word) : Kind → Word
  | .inc => a+1
  | .equ => if a == b then 1 else 0
  | .neq => if a != b then 1 else 0
  | .gth => if a < b then 1 else 0
  | .lth => if a > b then 1 else 0
  | .add => a+b
  | .sub => b-a
  | .mul => a*b
  | .div => b/a
  | .and => a &&& b
  | .ora => a ||| b
  | .eor => a ^^^ b
  | .sft =>
    let s := a.setWidth 8
    (b >>> (s &&& 0x0f).toNat) <<< (s >>> 4).toNat

structure Columns (R : Type) where
  inc : Lane R 16
  add : Lane R 16
  sub : Lane R 16
  eq : Lane R 16
  both : Lane R 16
  mul : MulDiv.Columns R 16
  right : Shift.Columns R 16
  left : Shift.Columns R 16

variable {R : Type}

def lo (a : Lane R 16) : Lane R 4 := fun i => a ⟨i.val,by omega⟩
def hi (a : Lane R 16) : Lane R 4 := fun i => a ⟨4+i.val,by omega⟩
def nibble (a : Word) := (a >>> 4).setWidth 4

def flag [Zero R] (x : R) : Lane R 16 := fun i => if i.val = 0 then x else 0

def honest (f : Binary) (div : Bool) (a b : Word) : Columns f.K where
  inc := Add.honest f a 1 false
  add := Add.honest f a b false
  sub := Add.honest f b (~~~a) true
  eq := ZeroTest.honest f.K (a ^^^ b)
  both := bits f.K (a &&& b)
  mul := MulDiv.honest f div a b
  right := Shift.honest f.K false b (a.setWidth 4)
  left := Shift.honest f.K true (b >>> (a.setWidth 4).toNat) (nibble a)

def residuals [CommRing R] (div : R) (a b : Lane R 16) (w : Columns R) :=
  Add.residuals a (bits R 1#16) 0 w.inc ++ Add.residuals a b 0 w.add ++
  Add.residuals b (complement a) 1 w.sub ++ ZeroTest.residuals (fun i => a i + b i) w.eq ++
  equal w.both (fun i => a i * b i) ++ MulDiv.residuals div a b w.mul ++
  Shift.residuals false b (lo a) w.right ++ Shift.residuals true w.right.output (hi a) w.left

def result [CommRing R] (a b : Lane R 16) (w : Columns R) : Kind → Lane R 16
  | .inc => Add.output a (bits R 1#16) 0 w.inc
  | .equ => flag (w.eq 15)
  | .neq => flag (1-w.eq 15)
  | .gth => flag (w.sub 15 - w.eq 15)
  | .lth => flag (1-w.sub 15)
  | .add => Add.output a b 0 w.add
  | .sub => Add.output b (complement a) 1 w.sub
  | .mul => fun i => Air.Mul.output a w.mul.factor w.mul.aux.product ⟨i.val,by omega⟩
  | .div => w.mul.factor
  | .and => w.both
  | .ora => fun i => a i + b i + w.both i
  | .eor => fun i => a i + b i
  | .sft => w.left.output

theorem lo_bits [Zero R] [One R] (a : Word) : lo (bits R a) = bits R (a.setWidth 4) := by
  funext i
  simp only [lo,bits,BitVec.getLsbD_setWidth,decide_eq_true i.isLt,Bool.true_and]

theorem hi_bits [Zero R] [One R] (a : Word) : hi (bits R a) = bits R (nibble a) := by
  funext i
  simp only [hi,bits,nibble,BitVec.getLsbD_setWidth,decide_eq_true i.isLt,Bool.true_and,
    BitVec.getLsbD_ushiftRight]

theorem correct (f : Binary) (div : Bool) (a b : Word) (w : Columns f.K) :
    Vanish (residuals (liftBit div) (bits f.K a) (bits f.K b) w) ↔ w = honest f div a b := by
  have plus (x y : Word) (c : Lane f.K 16) : Vanish (Add.residuals (bits f.K x) (bits f.K y) 0 c) ↔
      c = Add.honest f x y false := Add.correct f x y false c
  have minus (x y : Word) (c : Lane f.K 16) :
      Vanish (Add.residuals (bits f.K x) (complement (bits f.K y)) 1 c) ↔
      c = Add.honest f x (~~~y) true := by rw [← bits_not]; exact Add.correct f x _ true c
  cases w
  simp only [residuals,vanish_append,plus,minus,← bits_xor f,ZeroTest.correct,equal_iff,
    ← bits_and f,MulDiv.correct,lo_bits,hi_bits,Shift.correct,honest,Columns.mk.injEq,and_assoc]
  constructor
  · rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,h⟩
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,(Shift.correct true _ _ _).mp h⟩
  · rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,(Shift.correct true _ _ _).mpr rfl⟩

end Uxn.ZK.Proof.Universal.Cpu.Alu

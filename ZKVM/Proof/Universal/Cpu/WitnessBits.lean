import ZKVM.Proof.Universal.Cpu.PageUnit

/-! Every honest CPU wire is a bit independently of the extension
field. Transport the witness over the base field directly, including
the ALU advice and each multiplication stage. -/
namespace Uxn.ZK.Proof.Universal.Cpu.WitnessBits
open Cpu.Air Proximity
variable (f : Binary) {n : Nat}

abbrev B := Binary.base.K

def embed (x : B) : f.K := liftBit (decide (x = 1))

theorem zero : embed f 0 = 0 := by simp [embed,liftBit]
theorem one : embed f 1 = 1 := by simp [embed,liftBit]

theorem flag (b : Bool) : embed f (liftBit b) = liftBit b := by
  cases b
  · exact zero f
  · exact one f

theorem product (a b : Bool) :
    embed f (liftBit a * liftBit b) = liftBit a * liftBit b := by
  cases a <;> cases b <;> simp [liftBit,zero,one]

theorem lane (b : BitVec n) : embed f ∘ bits B b = bits f.K b :=
  funext fun _ => flag f _

theorem carry (x y : BitVec n) (c : Bool) :
    embed f ∘ Add.honest Binary.base x y c = Add.honest f x y c :=
  funext fun _ => flag f _

theorem test (x : BitVec n) : embed f ∘ ZeroTest.honest B x = ZeroTest.honest f.K x :=
  funext fun _ => flag f _

theorem tree (r : B) (x : BitVec n) :
    Air.Tree.map (embed f) (Air.Tree.honest r x) = Air.Tree.honest (embed f r) x := by
  funext i j
  simp only [Air.Tree.map,Air.Tree.honest,apply_ite (embed f),zero]

theorem decoder (x : Byte) : (Decode.honest B x).map (embed f) = Decode.honest f.K x := by
  simp only [Decode.honest,Decode.Columns.map,tree,apply_ite (embed f),one,zero]

theorem tests (b : Window) :
    Tests.map (embed f) (Tests.honest B b) = Tests.honest f.K b :=
  funext fun _ => test f _

theorem selector (b : Window) :
    (Select.honest Binary.base b).map (embed f) = Select.honest f b := by
  have singleton (s : Shape) : embed f ∘ Shape.single B s = Shape.single f.K s := by
    funext j
    simp only [Shape.single,Function.comp_apply,apply_ite (embed f),zero,one]
  simp only [Select.honest,Select.Columns.map,decoder,tests,singleton]

theorem stack (v : Input) : (Stack.honest Binary.base v).map (embed f) = Stack.honest f v := by
  have weighted (b : Bool) (x : Byte) :
      embed f ∘ (fun i => liftBit b * bits B x i) = fun i => liftBit b * bits f.K x i :=
    funext fun _ => product f _ _
  simp only [Stack.honest,Stack.Columns.map,lane,carry,weighted]

theorem address (v : Input) :
    (Address.honest Binary.base v).map (embed f) = Address.honest f v := by
  simp only [Address.honest,Address.Columns.map,carry]

theorem shift (b : Bool) (x : Word) (s : BitVec 4) :
    (Shift.honest B b x s).map (embed f) = Shift.honest f.K b x s := by
  simp only [Shift.honest,Shift.Columns.map,lane,tree,one]

theorem stage (x y : BitVec n) (i : Fin n) :
    (Air.Mul.honestStage Binary.base x y i).map (embed f) = Air.Mul.honestStage f x y i := by
  simp only [Air.Mul.honestStage,Air.Mul.Stage.map,lane,carry]

theorem mul (x y : BitVec n) :
    Air.Mul.map (embed f) (Air.Mul.honest Binary.base x y) = Air.Mul.honest f x y :=
  funext fun i => stage f x y i

theorem cert (d : Bool) (x y z : BitVec n) :
    (MulDiv.cert Binary.base d x y z).map (embed f) = MulDiv.cert f d x y z := by
  simp only [MulDiv.cert,MulDiv.honestAux,MulDiv.Columns.map,lane,carry,mul,test,product]

theorem div (d : Bool) (x y : Word) :
    (MulDiv.honest Binary.base d x y).map (embed f) = MulDiv.honest f d x y := by
  unfold MulDiv.honest
  split <;> exact cert f _ _ _ _

theorem alu (d : Bool) (x y : Word) :
    (Alu.honest Binary.base d x y).map (embed f) = Alu.honest f d x y := by
  simp only [Alu.honest,Alu.Columns.map,div,carry,test,lane,shift]

theorem aux (r : Regs) (b : Window) : (Aux.honest Binary.base r b).map (embed f) =
    Aux.honest f r b := by
  simp only [Aux.honest,Aux.map,selector,stack,address,lane,alu]

private theorem blank : embed f ∘ (fun _ : Fin n => (0 : B)) = fun _ => 0 :=
  funext fun _ => zero f

theorem slot (x : Option Access) : (Slot.encode B x).map (embed f) = Slot.encode f.K x := by
  cases x <;> simp only [Slot.encode,Slot.map,zero,one,blank,lane]

theorem registers (r : Regs) :
    (Registers.encode B r).map (embed f) = Registers.encode f.K r := by
  simp only [Registers.encode,Registers.map,lane,flag]

theorem retire (t : Retire) :
    (Retirement.encode B t).map (embed f) = Retirement.encode f.K t := by
  unfold Retirement.encode
  split <;> simp only [Retirement.map,registers,flag,one,zero,lane,blank]

theorem row (r : Regs) (xs : List Access) (t : Retire) :
    (Row.encode B r xs t).map (embed f) = Row.encode f.K r xs t := by
  simp only [Row.encode,Row.map,registers,slot,retire]

theorem body (r : Regs) (xs : List Access) (t : Retire) :
    (Body.honest Binary.base r xs t).map (embed f) = Body.honest f r xs t := by
  simp only [Body.honest,Body.map,row,aux]

end Uxn.ZK.Proof.Universal.Cpu.WitnessBits

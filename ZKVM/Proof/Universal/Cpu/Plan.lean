import ZKVM.Proof.Universal.Cpu.AluResult
import ZKVM.Proof.Universal.Cpu.Route
import ZKVM.Proof.Universal.Cpu.Window

/-! Static routing of byte accesses. The old bytes are numbered from
the fetch at slot zero. Stack source and destination are relative to
the return-mode bit. Keep mode affects only the base of the pushes. -/
namespace Uxn.ZK.Proof.Universal.Cpu
open Host

inductive Device where
  | vector | stdout | stderr | name | length | read | plain
  deriving DecidableEq

def device : Byte → Device
  | Port.Console.vectorLow => .vector
  | Port.Console.write => .stdout
  | Port.Console.error => .stderr
  | Port.File.nameLow => .name
  | Port.File.lengthLow => .length
  | Port.File.readLow => .read
  | _ => .plain

inductive Shape where
  | ordinary (op : Op) (short : Bool)
  | jcnTaken (short : Bool)
  | deo (short : Bool) (action : Device)
  | brk | jci (taken : Bool) | jmi | jsi
  | literal (short : Bool)

def shape (b : Window) : Instruction → Shape
  | .brk => .brk
  | .jci => .jci (b 1 != 0)
  | .jmi => .jmi
  | .jsi => .jsi
  | .lit s _ => .literal s
  | .normal op m =>
    match op with
    | .deo => .deo m.short (device (if m.short then b 1 + 1 else b 1))
    | .jcn => if (b (if m.short then 3 else 2)) != 0 then .jcnTaken m.short
      else .ordinary .jcn m.short
    | _ => .ordinary op m.short

namespace Plan

inductive W where
  | pc | pc1 | pc2 | pc3 | skip
  | rel | relNext | absNext | zeroNext | imm1 | imm2
  | vector | name | length
  | byte (i : Nat)
  | pair (hi lo : Nat)
  | little (hi lo : Nat)
  | alu (k : Alu.Kind)
  | zero

inductive B where
  | old (i : Nat)
  | high (x : W) | low (x : W)
  | constant (x : Byte)
  | nextPort

inductive Address where
  | ram (w : W)
  | port (b : B)
  | pop (i : Nat)
  | push (i : Nat)
  | other (i : Nat)

inductive Call where
  | read (addr : Address)
  | write (addr : Address) (value : B)

inductive Print where
  | none | stdout (x : B) | stderr (x : B)

end Plan
open Plan

structure Plan where
  calls : List Call := []
  pops : Nat := 0
  pushes : Nat := 0
  cross : Bool := false
  pc : W := .pc1
  vector : W := .vector
  name : W := .name
  setName : Bool := false
  length : W := .length
  brk : Bool := false
  out : Print := .none
  a : W := .zero
  b : W := .zero

namespace Plan

def width (s : Bool) : Nat := if s then 2 else 1

def operand (s : Bool) (i : Nat) : W := if s then .little (i+1) i else .byte i

def reads (n : Nat) := (List.range n).map fun i => Call.read (.pop (i+1))

def puts (s : Bool) (i : Nat) (x : W) (addr : Nat → Address := .push) : List Call :=
  if s then [.write (addr i) (.high x),.write (addr (i+1)) (.low x)]
  else [.write (addr i) (.low x)]

def arithmetic (k : Alu.Kind) (s : Bool) : Plan :=
  let first := if k.op matches .sft then false else s
  let count := width first + (if k.op matches .inc then 0 else width s)
  let out := s && !k.test
  { pops := count, pushes := width out
    calls := reads count ++ puts out 0 (.alu k)
    a := operand first 1, b := if k.op matches .inc then .zero else operand s (1+width first) }

def shuffle (s : Bool) (n : Nat) (order : List Nat) : Plan :=
  let w := width s
  { pops := n*w, pushes := order.length*w
    calls := reads (n*w) ++ order.zipIdx.flatMap fun (a,i) => puts s (i*w) (operand s (1+a*w)) }

def jump (s : Bool) : W := if s then .little 2 1 else .rel

def branch (s taken : Bool) : Plan :=
  { pops := width s + 1, calls := reads (width s + 1), pc := if taken then jump s else .pc1 }

def memory (s store : Bool) (n : Nat) (addr next : Address) : Plan :=
  if store then
    let x := operand s (1+n)
    { pops := n + width s
      calls := reads (n+width s) ++
        if s then [.write addr (.high x),.write next (.low x)] else [.write addr (.low x)] }
  else
    { pops := n, pushes := width s
      calls := reads n ++ [.read addr] ++ (if s then [.read next] else []) ++
        puts s 0 (if s then .pair (1+n) (2+n) else .byte (1+n)) }

def success : List Call :=
  [.write (.port (.constant Port.File.success)) (.constant 0),
   .write (.port (.constant (Port.File.success+1))) (.constant 0)]

def latch (p : Byte) : List Call :=
  [.read (.port (.constant p)),.read (.port (.constant (p+1)))]

def output (s : Bool) (d : Device) : Plan :=
  let x := operand s 2
  let base : Plan :=
    { pops := 1 + width s
      calls := reads (1+width s) ++
        if s then [.write (.port (.old 1)) (.high x),.write (.port .nextPort) (.low x)]
        else [.write (.port (.old 1)) (.low x)] }
  let v := if s then W.pair 6 7 else .pair 4 5
  match d with
  | .vector => {base with calls := base.calls ++ latch Port.Console.vector, vector := v}
  | .stdout => {base with out := .stdout (.low x)}
  | .stderr => {base with out := .stderr (.low x)}
  | .name =>
    {base with calls := base.calls ++ latch Port.File.name ++ success, setName := true, name := v}
  | .length => {base with calls := base.calls ++ latch Port.File.length, length := v}
  | .read => {base with calls := base.calls ++ success}
  | .plain => base

def immediate : List Call := [.read (.ram .pc1),.read (.ram .pc2)]

def normal (s : Bool) : Op → Plan
  | .inc => arithmetic .inc s
  | .pop => shuffle s 1 []
  | .nip => shuffle s 2 [0]
  | .swp => shuffle s 2 [0,1]
  | .rot => shuffle s 3 [1,0,2]
  | .dup => shuffle s 1 [0,0]
  | .ovr => shuffle s 2 [1,0,1]
  | .equ => arithmetic .equ s
  | .neq => arithmetic .neq s
  | .gth => arithmetic .gth s
  | .lth => arithmetic .lth s
  | .jmp => {pops := width s, calls := reads (width s), pc := jump s}
  | .jcn => branch s false
  | .jsr =>
    {pops := width s, pushes := 2, cross := true,
      calls := reads (width s) ++ puts true 0 .pc1 .other,pc := jump s}
  | .sth =>
    {pops := width s,pushes := width s,cross := true,
      calls := reads (width s) ++ puts s 0 (operand s 1) .other}
  | .ldz => memory s false 1 (.ram (.byte 1)) (.ram .zeroNext)
  | .stz => memory s true 1 (.ram (.byte 1)) (.ram .zeroNext)
  | .ldr => memory s false 1 (.ram .rel) (.ram .relNext)
  | .str => memory s true 1 (.ram .rel) (.ram .relNext)
  | .lda => memory s false 2 (.ram (.little 2 1)) (.ram .absNext)
  | .sta => memory s true 2 (.ram (.little 2 1)) (.ram .absNext)
  | .dei => memory s false 1 (.port (.old 1)) (.port .nextPort)
  | .deo => output s .plain
  | .add => arithmetic .add s
  | .sub => arithmetic .sub s
  | .mul => arithmetic .mul s
  | .div => arithmetic .div s
  | .and => arithmetic .and s
  | .ora => arithmetic .ora s
  | .eor => arithmetic .eor s
  | .sft => arithmetic .sft s

def build : Shape → Plan
  | .ordinary op s => normal s op
  | .jcnTaken s => branch s true
  | .deo s d => output s d
  | .brk => { brk := true }
  | .jci true => {pops := 1,calls := reads 1 ++ immediate,pc := .imm2}
  | .jci false => {pops := 1,calls := reads 1,pc := .skip}
  | .jmi => {calls := immediate,pc := .imm1}
  | .jsi => {calls := immediate ++ puts true 0 .pc3,pushes := 2,pc := .imm1}
  | .literal false =>
    {calls := [.read (.ram .pc1),.write (.push 0) (.old 1)],pushes := 1,pc := .pc2}
  | .literal true =>
    {calls := [.read (.ram .pc1),.write (.push 0) (.old 1),
      .read (.ram .pc2),.write (.push 1) (.old 3)],pushes := 2,pc := .pc3}

end Plan
end Uxn.ZK.Proof.Universal.Cpu

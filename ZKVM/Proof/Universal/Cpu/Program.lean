import ZKVM.Proof.Universal.Bus

/-! A straight-line bus program after opcode decoding. All addresses and
values are supplied by registers or earlier byte reads. The push and pop
continuations preserve the order of accesses even across wraparound. -/
namespace Uxn.ZK.Proof.Universal
namespace Cpu

abbrev Code := Bus Retire

def finish (r : Regs) : Code := .done ⟨r,false,[]⟩

def pointer (r : Regs) (ret : Bool) := if ret then r.rsp else r.wsp
def stack (ret : Bool) := if ret then Loc.rst else Loc.wst
def setPtr (r : Regs) (ret : Bool) (p : Byte) :=
  if ret then { r with rsp := p } else { r with wsp := p }

/-- The extra cursor moves on every pop. Keep mode suppresses only
the update of the physical pointer. -/
structure Source where
  r : Regs
  cursor : Byte

def beginStack (r : Regs) (m : Mode) : Source := ⟨r,pointer r m.ret⟩

def pop8 (m : Mode) (s : Source) (k : Byte → Source → Code) : Code :=
  let p := s.cursor - 1
  .read (stack m.ret p) fun b =>
    k b ⟨if m.keep then s.r else setPtr s.r m.ret p,p⟩

def pop16 (m : Mode) (s : Source) (k : Word → Source → Code) : Code :=
  pop8 m s fun lo t => pop8 m t fun hi u =>
    k (lo.setWidth 16 ||| (hi.setWidth 16 <<< 8)) u

def pop (m : Mode) (s : Source) (k : Word → Source → Code) : Code :=
  if m.short then pop16 m s k else pop8 m s fun b t => k (b.setWidth 16) t

def push8 (ret : Bool) (r : Regs) (x : Byte) (k : Regs → Code) : Code :=
  let p := pointer r ret
  .write (stack ret p) x (k (setPtr r ret (p + 1)))

def push (ret short : Bool) (r : Regs) (x : Word) (k : Regs → Code) : Code :=
  let low := fun t => push8 ret t (x.setWidth 8) k
  if short then push8 ret r ((x >>> 8).setWidth 8) low else low r

def jump (r : Regs) (short : Bool) (x : Word) :=
  { r with pc := if short then x else r.pc + (x.setWidth 8).signExtend 16 }

def load (m : Mode) (r : Regs) (addr : BitVec d) : Code :=
  .read (.ram (addr.setWidth 16)) fun b =>
    if m.short then
      .read (.ram ((addr + 1).setWidth 16)) fun lo => push m.ret true r (b ++ lo) finish
    else push m.ret false r (b.setWidth 16) finish

def save (m : Mode) (s : Source) (addr : BitVec d) : Code :=
  pop m s fun x t =>
    .write (.ram (addr.setWidth 16)) ((if m.short then x >>> 8 else x).setWidth 8)
      (if m.short then .write (.ram ((addr + 1).setWidth 16)) (x.setWidth 8) (finish t.r)
       else finish t.r)

def wordAt (p : Byte) (k : Word → Code) : Code :=
  .read (.port p) fun hi => .read (.port (p+1)) fun lo => k (hi ++ lo)

/-- Closed host. A file read always fails and clears the success word.
The console vector is latched only on a write to the low port. -/
def deo (r : Regs) (p x : Byte) : Code :=
  open Host in
  .write (.port p) x <| match p with
    | Port.Console.vectorLow => wordAt Port.Console.vector fun v => finish { r with vector := v }
    | Port.Console.write => .done ⟨r,false,[.stdout (UInt8.ofBitVec x)]⟩
    | Port.Console.error => .done ⟨r,false,[.stderr (UInt8.ofBitVec x)]⟩
    | Port.File.nameLow => wordAt Port.File.name fun v =>
        .write (.port Port.File.success) 0
          (.write (.port (Port.File.success+1)) 0 (finish { r with name := some v }))
    | Port.File.lengthLow => wordAt Port.File.length fun v => finish { r with length := v }
    | Port.File.readLow => .write (.port Port.File.success) 0
        (.write (.port (Port.File.success+1)) 0 (finish r))
    | _ => finish r

def normal (r : Regs) (op : Op) (m : Mode) : Code :=
  let s := beginStack r m
  let put := push m.ret m.short
  let combine (f : Word → Word → Word) :=
    pop m s fun a t => pop m t fun b u => put u.r (f a b) finish
  let compare (f : Word → Word → Byte) :=
    pop m s fun a t => pop m t fun b u => push8 m.ret u.r (f a b) finish
  match op with
  | .inc => pop m s fun x t => put t.r (x + 1) finish
  | .pop => pop m s fun _ t => finish t.r
  | .nip => pop m s fun a t => pop m t fun _ u => put u.r a finish
  | .swp => pop m s fun a t => pop m t fun b u => put u.r a fun v => put v b finish
  | .rot => pop m s fun a t => pop m t fun b u => pop m u fun c v =>
      put v.r b fun w => put w a fun z => put z c finish
  | .dup => pop m s fun a t => put t.r a fun u => put u a finish
  | .ovr => pop m s fun a t => pop m t fun b u =>
      put u.r b fun v => put v a fun w => put w b finish
  | .equ => compare (fun a b => if a == b then 1 else 0)
  | .neq => compare (fun a b => if a != b then 1 else 0)
  | .gth => compare (fun a b => if a < b then 1 else 0)
  | .lth => compare (fun a b => if a > b then 1 else 0)
  | .jmp => pop m s fun x t => finish (jump t.r m.short x)
  | .jcn => pop m s fun x t => pop8 m t fun b u =>
      if b != 0 then finish (jump u.r m.short x) else finish u.r
  | .jsr => pop m s fun x t =>
      push (!m.ret) true t.r t.r.pc fun u => finish (jump u m.short x)
  | .sth => pop m s fun x t => push (!m.ret) m.short t.r x finish
  | .ldz => pop8 m s fun i t => load m t.r i
  | .stz => pop8 m s fun i t => save m t i
  | .ldr => pop8 m s fun i t => load m t.r (r.pc + i.signExtend 16)
  | .str => pop8 m s fun i t => save m t (r.pc + i.signExtend 16)
  | .lda => pop16 m s fun i t => load m t.r i
  | .sta => pop16 m s fun i t => save m t i
  | .dei => pop8 m s fun p t =>
      if m.short then wordAt p fun x => put t.r x finish
      else .read (.port p) fun b => put t.r (b.setWidth 16) finish
  | .deo => pop8 m s fun p t => pop m t fun x u =>
      if m.short then .write (.port p) ((x >>> 8).setWidth 8) (deo u.r (p+1) (x.setWidth 8))
      else deo u.r p (x.setWidth 8)
  | .add => combine (· + ·)
  | .sub => combine (fun a b => b - a)
  | .mul => combine (· * ·)
  | .div => combine (fun a b => b / a)
  | .and => combine (· &&& ·)
  | .ora => combine (· ||| ·)
  | .eor => combine (· ^^^ ·)
  | .sft => pop8 m s fun shift t => pop m t fun x u =>
      put u.r ((x >>> (shift &&& 0x0f).toNat) <<< (shift >>> 4).toNat) finish

def immediate (r : Regs) (k : Word → Regs → Code) : Code :=
  .read (.ram r.pc) fun hi => .read (.ram (r.pc+1)) fun lo =>
    k (hi ++ lo) {r with pc := r.pc + 1 + 1}

def literal (ret : Bool) (r : Regs) (k : Regs → Code) : Code :=
  .read (.ram r.pc) fun x => push8 ret {r with pc := r.pc+1} x k

def execute (r : Regs) : Instruction → Code
  | .brk => .done ⟨r,true,[]⟩
  | .jci => pop8 ⟨false,false,false⟩ ⟨r,r.wsp⟩ fun b t =>
      if b != 0 then immediate t.r fun x u => finish {u with pc := u.pc+x}
      else finish {t.r with pc := t.r.pc+2}
  | .jmi => immediate r fun x t => finish {t with pc := t.pc+x}
  | .jsi => immediate r fun x t => push true true t t.pc fun u => finish {u with pc := u.pc+x}
  | .lit short ret =>
      let last := fun t => literal ret t finish
      if short then literal ret r last else last r
  | .normal op m => normal r op m

end Cpu

def cpu (r : Regs) : Bus Retire :=
  .read (.ram r.pc) fun b => Cpu.execute {r with pc := r.pc + 1} (Instruction.ofByte b)

end Uxn.ZK.Proof.Universal

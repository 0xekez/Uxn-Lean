import ZKVM.Proof.Universal.Prepare
import ZKVM.Proof.Universal.ControllerWires

/-! Construct the private column data once per actual instruction.
A page stores one primary CPU row, two controller states (hold and
advance), and only the short packet and multiplier tails per subrow.
All idle prefix and suffix positions reuse these records. -/
namespace Uxn.ZK.Proof.Universal.Controller.CacheTable
open Cpu Cpu.Air Cpu.PageUnit AdjacentAir Geometry Proximity
variable {R : Type} {c h d : Nat}

abbrev Lookup := Nat → Nat → Console.Cell

/-- Precompute UTF-8 bytes once and use random access to both cursors. -/
def directory (args : List String) := args.toArray.map (fun a => a.toUTF8.data)

def lookup (dir : Array (Array UInt8)) (i j : Nat) : Console.Cell :=
  ⟨(dir[i]?.getD #[])[j]?.getD 0,decide (dir.size ≤ i+1)⟩

theorem lookup_eq (args : List String) : lookup (directory args) = Console.lookup args := by
  funext i j
  have last : decide (args.length ≤ i+1) = (args.drop (i+1)).isEmpty := by
    rw [Bool.eq_iff_iff]
    simp
  simp only [lookup,directory,Console.lookup,Console.current,Array.getElem?_map,Array.size_map,
    List.getElem?_toArray,List.size_toArray,Array.getElem?_toList,last]
  cases args[i]? <;> rfl

def request (get : Lookup) (u : Console.Tick) : Option Arguments.Packet :=
  match u.prior.mode with
  | .poll (.arg i j) => some ⟨i,j,get i j⟩
  | _ => none

theorem request_eq (args : List String) :
    request (Console.lookup args) = (fun u => u.request args) := by
  funext u
  unfold request Console.Tick.request
  rcases u.prior.mode with _|k|⟨_,_,k⟩|⟨⟨i,j⟩|_|_⟩ <;> rfl

private def cellAt (get : Lookup) : Frame → Console.Cell
  | none => ⟨0,false⟩
  | some u =>
    match u.prior.mode with
    | .poll (.arg i j) => get i j
    | _ => ⟨u.sample.token.getD 0,false⟩

private theorem cellAt_eq (x : PublicInput) (t : Frame) :
    cellAt (Console.lookup x.args) t = byte x t := by
  cases t with
  | none => rfl
  | some u =>
    simp only [cellAt,byte,cell]
    rcases u.prior.mode with _|k|⟨_,_,k⟩|⟨⟨i,j⟩|_|_⟩ <;> rfl

/-- A tail-recursive pass over samples, sharing the indexed lookup
with the host witness and the argument bus. -/
private def capture (get : Lookup) (empty : Bool) :
    List Sample → Console.State → Bool → Array Console.Tick → Array Console.Tick
  | [], _, _, ts => ts
  | a::as, s, eof, ts =>
    let e := (Console.step cpu empty get s).supply a.accesses
    let out := ts.push ⟨s,eof,a,e⟩
    match e with
    | .stop _ => out
    | .move next _ => capture get empty as next eof out
    | .input r => capture get empty as (Console.read r a.token) a.token.isNone out

def frames (x : PublicInput) (get : Lookup) (rs : List Sample) :=
  capture get x.args.isEmpty rs (Console.initial x) false #[]

theorem frames_eq (x : PublicInput) (rs : List Sample) :
    frames x (Console.lookup x.args) rs = (Film x rs).toArray := by
  suffices ∀ (s : Console.State) (eof : Bool) (ts : Array Console.Tick),
      (capture (Console.lookup x.args) x.args.isEmpty rs s eof ts).toList =
        ts.toList ++ Console.ticks x.args s eof rs by
    simpa [frames,Film] using congrArg List.toArray (this (Console.initial x) false #[])
  induction rs with
  | nil => simp [capture,Console.ticks]
  | cons a as ih =>
    intro s eof ts
    simp only [capture,Console.ticks,Console.action]
    cases (Console.step cpu x.args.isEmpty (Console.lookup x.args) s).supply a.accesses <;> simp [ih]

private def hostAt (c h : Nat) (x : PublicInput) (u : Frame) (a : Data)
    (b : Console.Cell) (en : Bool) :=
  let v := typed (Scalar c h) x.logSteps en (before u) a b
  let arm := if en then
    match u with
    | none => Arm.padding
    | some r => choose r.prior a b r.sample.token
  else Arm.hold
  HostCols.honest (FieldAt c h) x.logSteps en (before u) a b
    (v.destination x.args.isEmpty arm) arm

private theorem hostAt_eq (x : PublicInput) (t : Frame) (en : Bool) :
    hostAt c h x t (device t) (byte x t) en = fill c h x t en := rfl

structure Cached (R : Type) (d : Nat) where
  primary : Vector R 1605
  tails : Vector (Vector R 256) 16
  held : Vector R (HostCols.width d)
  active : Vector R (HostCols.width d)

/-- Narrow, strict compilation boundaries prevent the generator from
being moved under the column-index argument by eta expansion. -/
@[noinline, nospecialize] private def front (v : Body R) : Vector R 1605 :=
  Vector.ofFn v.write

@[noinline, nospecialize] private def tail (p : Lane R 1605) (s : Slots.Product.Row R)
    (ctrl : SlotRouter.Signals R) (aux : Lane R 34) (slot : Slot R) : Vector R 256 :=
  let all := PageUnit.layout.symm (Repeated.pack p s,ctrl,aux,slot)
  Vector.ofFn (all ∘ Fin.natAdd 1605)

@[noinline, nospecialize] private def host (v : HostCols R d) : Vector R (HostCols.width d) :=
  Vector.ofFn (HostCols.layout.symm v)

def build (c h : Nat) (x : PublicInput) (get : Lookup) (t : Frame) : Cached (Scalar c h) x.logSteps :=
  let a := device t
  let b := cellAt get t
  let f := FieldAt c h
  let main := front (Body.honest f a.regs a.accesses a.retire)
  let (l,r) := Cpu.Stream.factors a.regs (window a.accesses)
  let signals := a.signals f.K
  let events := a.events
  let tails := Vector.ofFn fun i =>
    tail main.get (Slots.Product.honest f l r i) signals (SlotRouter.advice f.K a.accesses i)
      (Slot.encode f.K events[i.val]?)
  ⟨main,tails,host (hostAt c h x t a b false),host (hostAt c h x t a b true)⟩

def Cached.cpu (p : Cached R d) (i : Fin 16) : Lane R PageUnit.width :=
  Fin.append p.primary.get (p.tails[i.val]).get

def Cached.controller (p : Cached R d) (en : Bool) : Lane R (HostCols.width d) :=
  (if en then p.active else p.held).get

private theorem vector_get {A : Type} {n : Nat} (u : Fin n → A) :
    (Vector.ofFn u).get = u := funext fun _ => Vector.getElem_ofFn ..

theorem cpu_eq (x : PublicInput) (t : Frame) (i : Fin 16) :
    (build c h x (Console.lookup x.args) t).cpu i = PageUnit.witness (FieldAt c h) (device t) i := by
  let a := device t
  let f := FieldAt c h
  let main := (Body.honest f a.regs a.accesses a.retire).write
  have low : PageUnit.witness f a i ∘ Fin.castAdd 256 = main := by
    change (PageUnit.witness f a i ∘ PageUnit.cpuCols) ∘ Repeated.primary = _
    rw [PageUnit.witness_cpu]
    simp only [Repeated.honest,Cpu.Stream.factors,Repeated.pack_primary]
    rfl
  funext j
  cases j using Fin.addCases (m := 1605) (n := 256) with
  | left j =>
    rw [Cached.cpu,Fin.append_left]
    simp only [build,front,vector_get]
    exact (congrFun low j).symm
  | right j =>
    rw [Cached.cpu,Fin.append_right]
    simp only [build,front,tail,vector_get,Vector.getElem_ofFn,Function.comp_apply,
      PageUnit.witness,Repeated.honest,Cpu.Stream.factors]

theorem controller_eq (x : PublicInput) (t : Frame) (en : Bool) :
    (build c h x (Console.lookup x.args) t).controller en = HostCols.layout.symm (fill c h x t en) := by
  cases en <;> simp only [Cached.controller,build,host,vector_get,Bool.false_eq_true,↓reduceIte,cellAt_eq,hostAt_eq]

structure Pages (R : Type) (d : Nat) where
  entries : Array (Cached R d)
  stopped : Cached R d

def Pages.atTick (p : Pages R d) (n : Nat) : Cached R d :=
  p.entries[n]?.getD p.stopped

@[noinline] def collect (c h : Nat) (x : PublicInput) (get : Lookup) (ts : Array Console.Tick) :
    Pages (Scalar c h) x.logSteps :=
  ⟨ts.map (fun t => build c h x get (some t)),build c h x get none⟩

theorem collect_at (c h : Nat) (x : PublicInput) (ts : Array Console.Tick) (n : Nat) :
    (collect c h x (Console.lookup x.args) ts).atTick n = build c h x (Console.lookup x.args) ts[n]? := by
  simp only [Pages.atTick,collect,Array.getElem?_map]
  cases ts[n]? <;> rfl

/-- Convert the little-endian row without constructing a list
or shifting an arbitrary-precision word for each bit. -/
private def suffix (a : Fin h → Bool) (start : Nat) : (d : Nat) → start + d ≤ h → Fin (2^d)
  | 0, _ => ⟨0, by simp⟩
  | d+1, ok =>
    let n := suffix a (start+1) d (by omega)
    ⟨2*n.val + (a ⟨start,by omega⟩).toNat, by
      rw [pow_succ]
      have := Bool.toNat_le (a ⟨start,by omega⟩)
      omega⟩

private theorem suffix_bits (a : Fin h → Bool) (start d : Nat) (ok : start + d ≤ h)
    (i : Nat) (hi : i < d) :
    (suffix a start d ok).val.testBit i = a ⟨start+i,by omega⟩ := by
  induction d generalizing start i with
  | zero => omega
  | succ d ih =>
    rw [suffix]
    dsimp only
    cases i with
    | zero =>
      rw [Nat.testBit_zero]
      cases a ⟨start,by omega⟩ <;> simp [Nat.add_mod]
    | succ i =>
      rw [Nat.testBit_succ]
      have half (n : Nat) (b : Bool) : (2*n+b.toNat)/2 = n := by
        have := Bool.toNat_le b
        omega
      rw [half, ih (start+1) _ i (by omega)]
      congr 1
      ext
      dsimp
      omega

private def number (a : Row h) := suffix (h := h) a 0 h (by omega)

private theorem number_index (a : Row h) : number a = Adjacent.index a := by
  apply Adjacent.row_injective
  rw [Adjacent.row_index]
  funext i
  unfold Adjacent.row number
  rw [suffix_bits (h := h) a 0 h (by omega) i.val (show i.val < h from i.isLt)]
  congr 1
  apply Fin.ext
  exact Nat.zero_add _

def rows (x : PublicInput) (p : Pages (Scalar c h) x.logSteps) : Matrix c h (Grid.width x) :=
  Grid.matrix
    (fun j a =>
      let i := number a
      (p.atTick (tick x i)).cpu (Slots.slot i) j)
    (fun j a =>
      let i := number a
      (p.atTick (tick x i)).controller (enabled x i) j)

theorem rows_eq (c h : Nat) (x : PublicInput) (ts : Array Console.Tick) :
    rows x (collect c h x (Console.lookup x.args) ts) =
      Grid.matrix (c := c) (h := h)
        (fun j a =>
          let i := Adjacent.index a
          PageUnit.witness (FieldAt c h) (device ts[tick x i]?) (Slots.slot i) j)
        (Grid.pack (fun i => fill c h x ts[tick x i]? (enabled x i))) := by
  simp only [rows,number_index,collect_at,cpu_eq,controller_eq]
  rfl

end Uxn.ZK.Proof.Universal.Controller.CacheTable

import ZKVM.Proof.Universal.Branches

namespace Uxn.ZK.Proof.Universal.Controller
open Cpu Cpu.Air Cpu.PageUnit Cpu.SlotRouter AdjacentAir

/-- All argument accesses are tied to the two public cursors. -/
def demand (s : Console.State) (b : Console.Cell) : Option Arguments.Packet :=
  match s.mode with
  | .poll (.arg i j) => some ⟨i,j,b⟩
  | _ => none

def after (eof : Bool) (token : Option UInt8) : Console.Result → Status
  | .stop _ => none
  | .move t _ => some (t,eof)
  | .input r => some (Console.read r token,token.isNone)

def Permitted (exit : UInt32) (eof : Bool) (token : Option UInt8) : Console.Result → Prop
  | .stop c => c = exit
  | .move .. => True
  | .input _ => (eof = true → token = none)

def Arm.token (b : Console.Cell) : Arm → Option UInt8
  | .getByte => some b.value
  | _ => none

variable {K : Type} [Field K] {d : Nat}

structure Produces (out : Result K d) (s : Status) (w : Option Host.Write)
    (q : Option Arguments.Packet) : Prop where
  next : out.next = Link.encode K d s
  write : Writes.Typed out.write w
  query : out.query = liftBit q.isSome

def Conforms (out : Result K d) (exit : UInt32) (s : Console.State) (eof : Bool)
    (b : Console.Cell) (arm : Arm) (t : Console.Result) :=
  Permitted exit eof (arm.token b) t ∧
  Produces out (after eof (arm.token b) t) t.writes.head? (demand s b)

theorem writes_one {ws : List Host.Write} (h : ws.length ≤ 1) : ws = ws.head?.toList := by
  rcases ws with _|⟨w,_|⟨v,z⟩⟩ <;> simp_all

theorem typed_retire (a : Data) (h : a.Valid) :
    Writes.Typed (Writes.fromCpu (Retirement.encode K a.retire)) a.retire.writes.head? :=
  Writes.fromCpu_typed K _ _ (writes_one (Data.bounds h).2)

variable (K : Type) [Field K] (d : Nat) (x : PublicInput) (exit : UInt32) (a : Data)
    (b : Console.Cell) (r : Regs) (eof : Bool) (arm : Arm)

theorem reset_result (h : a.Valid) (ok : Route exit a b eof ⟨r,.reset⟩ arm) :
    Conforms ((typed K d true (some (⟨r,.reset⟩,eof)) a b).destination x.args.isEmpty arm)
      exit ⟨r,.reset⟩ eof b arm (Console.reset x.args.isEmpty a.retire) := by
  cases arm <;> simp [Route] at ok
  · rw [Console.reset,if_neg (by simp [ok])]
    refine ⟨trivial,⟨?_,typed_retire a h,rfl⟩⟩
    simp only [typed,Context.destination,Context.retired,Row.encode,state_encode]
    rfl
  · rw [Console.reset,if_pos ok.1,if_pos (by simp [ok.2])]
    refine ⟨trivial,⟨?_,typed_retire a h,rfl⟩⟩
    simp only [typed,Context.destination,Context.retired,Row.encode,state_encode]
    rfl
  · rw [Console.reset,if_pos ok.1,if_neg (by simpa using ok.2)]
    refine ⟨trivial,⟨?_,typed_retire a h,rfl⟩⟩
    simp only [typed,Context.destination,Context.retired,Row.encode,state_encode,Console.first]
    cases x.args.isEmpty <;> simp [after,Link.encode,Phase.encode,Work.encode,bits_zero]
    rfl

theorem eval_result (k : Console.Resume) (h : a.Valid) (ok : Route exit a b eof ⟨r,.eval k⟩ arm) :
    Conforms ((typed K d true (some (⟨r,.eval k⟩,eof)) a b).destination x.args.isEmpty arm)
      exit ⟨r,.eval k⟩ eof b arm (Console.finish a.retire k) := by
  cases arm <;> simp [Route] at ok
  all_goals
    refine ⟨trivial,⟨?_,typed_retire a h,rfl⟩⟩
    simp only [typed,Context.destination,Context.retired,Row.encode,state_encode,Console.finish,ok]
    rfl

theorem deliver_result (v t : Byte) (k : Console.Resume)
    (ok : Route exit a b eof ⟨r,.deliver v t k⟩ arm) :
    Conforms ((typed K d true (some (⟨r,.deliver v t k⟩,eof)) a b).destination x.args.isEmpty arm)
      exit ⟨r,.deliver v t k⟩ eof b arm (Console.deliver r k) := by
  cases arm <;> simp [Route] at ok
  · rw [Console.deliver,if_pos (by simp [ok])]
    exact ⟨trivial,⟨rfl,⟨rfl,rfl⟩,rfl⟩⟩
  · rw [Console.deliver,if_neg (by simpa using ok)]
    exact ⟨trivial,⟨rfl,⟨rfl,rfl⟩,rfl⟩⟩


theorem argument_result (i j : Nat) (ok : Route exit a b eof ⟨r,.poll (.arg i j)⟩ arm) :
    Conforms ((typed K d true (some (⟨r,.poll (.arg i j)⟩,eof)) a b).destination x.args.isEmpty arm)
      exit ⟨r,.poll (.arg i j)⟩ eof b arm
      (.move ⟨r,Console.argument i j b a.status⟩ []) := by
  cases arm <;> simp [Route] at ok
  · rw [Console.argument,if_pos (by simp [ok])]
    refine ⟨trivial,⟨?_,⟨rfl,rfl⟩,rfl⟩⟩
    simp only [typed,Context.destination,Context.send,after,Link.encode,Phase.encode,Work.encode,
      pointer,cursors,BitVec.ofNat_add]
    rfl
  · rename_i z last
    have no : ¬(a.status == 0 && b.value != 0) = true := by
      cases z <;> simp_all
    rw [Console.argument,if_neg no,ok.1]
    refine ⟨trivial,⟨?_,⟨rfl,rfl⟩,rfl⟩⟩
    cases last <;> simp [typed,Context.destination,Context.send,after,Link.encode,Phase.encode,
      Work.encode,Console.first,pointer,cursors,BitVec.ofNat_add,bits_zero]
    rfl

theorem input_result (ok : Route exit a b eof ⟨r,.poll .stdin⟩ arm) :
    Conforms ((typed K d true (some (⟨r,.poll .stdin⟩,eof)) a b).destination x.args.isEmpty arm)
      exit ⟨r,.poll .stdin⟩ eof b arm (Console.poll (Console.lookup x.args) r a.status .stdin) := by
  cases arm <;> simp [Route] at ok
  · rw [Console.poll,if_pos (by simpa using ok)]
    exact ⟨trivial,⟨rfl,⟨rfl,rfl⟩,rfl⟩⟩
  · rw [Console.poll,if_neg (by simp [ok])]
    exact ⟨fun _ => rfl,⟨rfl,⟨rfl,rfl⟩,rfl⟩⟩
  · rw [Console.poll,if_neg (by simp [ok.1]),ok.2]
    exact ⟨by simp [Permitted],⟨rfl,⟨rfl,rfl⟩,rfl⟩⟩

theorem halt_result (ok : Route exit a b eof ⟨r,.poll .done⟩ arm) :
    Conforms ((typed K d true (some (⟨r,.poll .done⟩,eof)) a b).destination x.args.isEmpty arm)
      exit ⟨r,.poll .done⟩ eof b arm (Console.poll (Console.lookup x.args) r a.status .done) := by
  cases arm <;> simp [Route] at ok
  exact ⟨ok,⟨rfl,⟨rfl,rfl⟩,rfl⟩⟩

theorem resolves (s : Console.State) (h : a.Valid) (ok : Route exit a b eof s arm)
    (hit : demand s b = Console.query x.args s.mode) :
    Conforms ((typed K d true (some (s,eof)) a b).destination x.args.isEmpty arm)
      exit s eof b arm (effect x.args a s) := by
  rcases s with ⟨r,_|k|⟨v,t,k⟩|⟨⟨i,j⟩|_|_⟩⟩
  · exact reset_result K d x exit a b r eof arm h ok
  · exact eval_result K d x exit a b r eof arm k h ok
  · exact deliver_result K d x exit a b r eof arm v t k ok
  · simp only [demand,Console.query,Option.some.injEq,Arguments.Packet.mk.injEq,true_and] at hit
    subst b
    exact argument_result K d x exit a _ r eof arm i j ok
  · exact input_result K d x exit a b r eof arm ok
  · exact halt_result K d x exit a b r eof arm ok

end Uxn.ZK.Proof.Universal.Controller

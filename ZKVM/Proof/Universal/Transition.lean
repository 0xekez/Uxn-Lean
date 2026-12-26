import ZKVM.Proof.Universal.Decision
import ZKVM.Proof.Universal.AdjacentAir.Peripherals.Core

namespace Uxn.ZK.Proof.Universal.Controller
open Cpu Cpu.Air Cpu.PageUnit Cpu.SlotRouter AdjacentAir

open Geometry ArgumentSlots
variable {c h : Nat} {x : PublicInput} {a : Data} {s : Status} {b : Console.Cell}
    {arm : Arm} {exit : UInt32} {t : Nat}

def current (x : PublicInput) (t : Nat) : Status → Prop
  | none => True
  | some (st,_) => ∃ past, Console.Aligned x.args t past st.mode

theorem follows {w : Option Host.Write} {q : Option Arguments.Packet} {u : Status}
    (advance : Advances x exit a s w q u) (ok : current x t s) : current x (t+1) u := by
  cases advance with
  | idle | stop => trivial
  | move m =>
    obtain ⟨past,h⟩ := ok
    exact ⟨_,Console.Aligned.move h m⟩
  | @input _ _ _ token =>
    cases token <;> exact ⟨[],trivial⟩

def report {K : Type} {d : Nat} (u : Context K d) (out : Result K d) : PortBits K d :=
  ⟨out.query,u.now.phase.work.index,u.now.phase.work.offset,u.payload,u.final⟩

variable {out : Result (Scalar c h) x.logSteps}

theorem check_lookup {st : Console.State} {eof : Bool}
    (cursor : current x t (some (st,eof))) (lt : t < x.steps)
    (flag : out.query = liftBit (demand st b).isSome)
    (read : ∀ p, Reports (report (typed _ _ true (some (st,eof)) a b) out) (some p) →
       p ∈ Arguments.table x) :
    demand st b = Console.query x.args st.mode := by
  rcases st with ⟨r,_|k|⟨v,t,k⟩|⟨⟨i,j⟩|_|_⟩⟩ <;> try rfl
  obtain ⟨_,_,_,it,jt,_⟩ := cursor
  have known := read ⟨i,j,b⟩ ⟨⟨lt_of_le_of_lt it lt,lt_of_le_of_lt jt lt⟩,by rw [report,flag]; rfl⟩
  have hb : b = Console.lookup x.args i j := (Arguments.mem_iff.mp known).2.2
  rw [hb]
  rfl

theorem live (valid : a.Valid) (cursor : current x t s) (lt : t < x.steps)
    (read : ∀ p, Reports (report (typed _ _ true s a b) out) (some p) → p ∈ Arguments.table x)
    (tests : Vanish ((typed _ _ true s a b).tests x.args.isEmpty exit out arm)) :
    ∃ u w q, Advances x exit a s w q u ∧ out.next = Link.encode _ _ u ∧
      Writes.Typed out.write w ∧ current x (t+1) u := by
  rw [Context.tests,vanish_append,legal_iff,Result.check_iff] at tests
  obtain ⟨legal,rfl⟩ := tests
  rcases s with _|⟨s,eof⟩
  · obtain ⟨rfl,mode⟩ := legal
    exact ⟨_,_,_,.idle mode,rfl,⟨rfl,rfl⟩,trivial⟩
  obtain ⟨device,route⟩ := legal
  have hit := check_lookup cursor lt (reports_query route x.args.isEmpty) read
  obtain ⟨allowed,formed⟩ := resolves (Scalar c h) x.logSteps x exit a b eof arm s valid route hit
  have done := advance (x := x) (a := a) (transaction x.args s valid device) allowed
  exact ⟨_,_,_,done,formed.next,formed.write,follows done cursor⟩

theorem paused {K : Type} [Field K] {d : Nat} (empty : Bool) (out : Result K d)
    (tests : Vanish ((typed _ _ false s a b).tests empty exit out arm)) :
    Produces out s none none := by
  rw [Context.tests,vanish_append,disabled,Result.check_iff] at tests
  obtain ⟨rfl,rfl⟩ := tests
  exact ⟨rfl,⟨rfl,rfl⟩,rfl⟩

theorem reports {st : Console.State} {eof : Bool} {u : Status} {w : Option Host.Write}
    (cursor : current x t (some (st,eof))) (lt : t < x.steps)
    (hit : demand st b = Console.query x.args st.mode)
    (formed : Produces out u w (demand st b)) :
    Reports (report (typed _ _ true (some (st,eof)) a b) out) (Console.query x.args st.mode) := by
  rw [← hit]
  have flag := formed.query
  rcases st with ⟨r,_|k|⟨v,t,k⟩|⟨⟨i,j⟩|_|_⟩⟩ <;> try exact flag
  obtain ⟨_,_,_,it,jt,_⟩ := cursor
  exact ⟨⟨lt_of_le_of_lt it lt,lt_of_le_of_lt jt lt⟩,by rw [report,flag]; rfl⟩

end Uxn.ZK.Proof.Universal.Controller

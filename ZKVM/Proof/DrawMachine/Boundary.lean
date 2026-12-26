import ZKVM.Proof.DrawMachine.Scan
import ZKVM.Proof.Compiler.Budget
import ZKVM.Proof.Stream.Port

/-! Translate between raw machine IO and framed strings in two linear passes. -/
namespace Uxn.ZK.Proof.Compiler.Routine

private def fetch : Routine (Option Bool) := move fun t => (t .io,edits .pop .keep .keep)

private def route : Option Bool → Routine (Unit ⊕ Unit)
  | none => give (.inr ())
  | some b => (cons b).toKey.map (fun _ => .inl ())

private def step (_ : Unit) := fetch.bind route

private theorem readRaw (x y : Bits) :
    (loop step ()).Acts ⟨x,frame y,[]⟩ (3*x.length+2) () ⟨[],frame (x.reverse ++ y),[]⟩ := by
  have pass : fetch.Acts ⟨x,frame y,[]⟩ 1 x.head? ⟨x.tail,frame y,[]⟩ := by
    cases x <;> exact moved (fun t => (t .io,edits .pop .keep .keep)) _
  induction x generalizing y with
  | nil =>
    exact Acts.stop (body := step) (a := ())
      (pass.bind (q := route) (given _ (.inr () : Unit ⊕ Unit)))
  | cons b x ih =>
    have put := (cons_bit [] x [] b y).key.map (fun _ => (.inl () : Unit ⊕ Unit))
    simp only [List.append_nil] at put
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 3*(x.length+1)+2 = 1+2+(3*x.length+2) by omega]
    exact Acts.again (body := step) (a := ()) (pass.bind (q := route) put)
      (ih (b::y) (by cases x <;> exact moved (fun t => (t .io,edits .pop .keep .keep)) _))

def wrap := ((put false).toKey.seq (loop step ())).seq (reverse.onStacks swapKey)

theorem wrapped (x : Bits) : wrap.Acts ⟨x,[],[]⟩ (7*x.length+7) () ⟨frame x,[],[]⟩ := by
  have mid := readRaw x []
  have last := (reversed [] [] [] x.reverse).onStacks swapKey
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at mid last
  rw [show 7*x.length+7 = 1+(3*x.length+2)+(4*x.length+4) by omega]
  exact ((put_bit [] x [] false).key.seq mid).seq last

private theorem writeRaw (x y : Bits) :
    (scan fun b => (put b).toKey).Acts ⟨frame x,y,[]⟩ (3*x.length+3) () ⟨[],x.reverse++y,[]⟩ := by
  induction x generalizing y with
  | nil => exact scan_nil _ [] _ _
  | cons b x ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 3*(x.length+1)+3 = 2+1+(3*x.length+3) by omega]
    have step := scan_bit (m := 3*x.length+3) (t := ⟨[],x.reverse++(b::y),[]⟩) (fun b => (put b).toKey) [] y [] (b := b) (x := x)
      (put_bit y (frame x ++ []) [] b).key
    simp only [List.append_nil] at step
    exact step (ih (b::y))

def unwrap := reverse.seq ((scan fun b => (put b).toKey).onStacks swapKey)

theorem unwrapped (x : Bits) : unwrap.Acts ⟨frame x,[],[]⟩ (7*x.length+7) () ⟨x,[],[]⟩ := by
  have start := reversed [] [] [] x
  have last := (writeRaw x.reverse []).onStacks swapKey
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at start last
  rw [show 7*x.length+7 = 4*x.length+4+(3*x.length+3) by omega]
  exact start.seq last

end Uxn.ZK.Proof.Compiler.Routine

namespace Uxn.ZK.Proof.Stream
open Compiler

/-- At the machine boundary, emit the raw output of a framed oracle routine.
Unwrapping preserves the final oracle and costs one linear pass. -/
theorem Sends.unframe {m : Cost.Access} {p : Routine Unit} {x y : Bits} {g h : Oracle} {t : Nat}
    (run : Sends (.oracle m) p x g t y h) :
    Moves (.oracle m) (p.seq Routine.unwrap) (frame x) [] g (t+(7*y.length+7)) () y [] h := by
  have pass := run [] []
  rw [List.append_nil,List.append_nil] at pass
  exact pass.seq (Moves.pure _ h (Routine.unwrapped y))

end Uxn.ZK.Proof.Stream

import ZKVM.Proof.TraceMachine.Execute

/-! Emit only the writes and exit code needed to reconstruct the public output. -/
namespace Uxn.ZK.Proof.Tracing
open Compiler Compute Logic Uxn.ZK.Proof.Stream
open Uxn.ZK.Proof.Global (Row Linked record)

def events : Writer where
  row x := Sources.marked x.move.write.toList
  last _ := []
  width := 19
  small x := by
    cases x.move.write with
    | none => exact Nat.zero_le _
    | some w =>
      change (frame (Code.writeBits w) ++ []).length ≤ 19
      rw [List.append_nil,frame_length,Circuits.write_size]
  stop _ := Nat.zero_le _

theorem events_data (xs : List Row) (q : Global.State) :
    events.data xs q = Sources.marked (Global.writes xs) := by
  induction xs with
  | nil => rfl
  | cons r xs ih =>
    rw [Writer.data,List.flatMap_cons,List.append_assoc,Global.writes_cons,Sources.marked_append]
    exact congrArg (events.row r ++ ·) ih

def status : Writer where
  row _ := []
  last q := Sources.exit (match q with | .live .. => 0 | .stopped c => c)
  width := 32
  small _ := Nat.zero_le _
  stop _ := (Sources.exit_size _).le

variable {I : Type} {e : Source I} {t : I → Nat} {q r : I → Global.State}
  {w : I → Stdin}

theorem Writer.emit (f : Writer) (time : Stream.Produces e (fun i => unary (t i)))
    (start : Stream.Produces e (fun i => Register.state.put (q i)))
    (stdin : Stream.Produces e (fun i => input (w i)))
    (link : ∀ i, Linked (q i) (record (t i) (q i) (w i)) (r i)) :
    Stream.Produces e (fun i => f.data (record (t i) (q i) (w i)) (r i)) := by
  choose n le act using fun i => f.carries (t i) (q i) (w i) (r i) (link i)
  have length : Fits e.toClock t := time.fits.mono fun _ => (unary_length _).ge
  have bound : Fits e.toClock (fun i => f.cost (t i) (input (w i)).length) := by
    have size := stdin.fits
    unfold Writer.cost Writer.clock
    with_reducible
      repeat' first | assumption | apply Fits.const | apply Fits.add | apply Fits.left (Poly.const _)
  exact (time.pair (start.append stdin)).apply f.exec (bound.mono le) act

end Uxn.ZK.Proof.Tracing

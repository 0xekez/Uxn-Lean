import ZKVM.Proof.TraceMachine.Word
import ZKVM.Proof.Global.Trace

/-! Only a tick requesting input consumes a byte. The final zero
tag is put back on every read of EOF. -/
namespace Uxn.ZK.Proof.Tracing
open Compiler Compiler.Routine Logic Global Compute Uxn.ZK.Proof.Stream

def tagged (b : UInt8) := true :: Sources.octet b
def input (w : Stdin) := w.flatMap tagged ++ [false]

theorem supply {I : Type} {e : Source I} {w : I → Stdin}
    (data : Stream.Produces e (fun i => Code.bits (w i))) :
    Stream.Produces e (fun i => input (w i)) :=
  (Register.byte.flat (xs := w) (Sources.Parse.bytes.read (x := w) data) tagged).append
    (Stream.Produces.const _ [false])

private def takeByte : Option Bool → Routine Token
  | some true => (receive 8).map fun x => some (Codec.byte.decode x)
  | _ => (cons false).map fun _ => none

def next (q : Global.State) : Routine Token :=
  if (Global.step q none).reads then uncons.bind takeByte else give none

theorem reads (q : Global.State) (w : Stdin) :
    (Row.ofInput q w).move.reads = (Global.step q none).reads := by
  rw [Row.move_ofInput]
  cases q with
  | stopped => rfl
  | live s eof => rw [Global.step,Global.step]; split <;> rfl

theorem next_cost (q : Global.State) (w : Stdin) :
    ∃ t ≤ 19, ∀ i k z, (next q).Acts ⟨frame (input w) ++ i,k,z⟩ t (Row.ofInput q w).token
      ⟨frame (input (suffix (Row.ofInput q w).move w)) ++ i,k,z⟩ := by
  rw [suffix,reads,next,Row.ofInput]
  by_cases h : (Global.step q none).reads = true
  · rw [if_pos h,if_pos h,if_pos h]
    cases w with
    | nil =>
      exact ⟨4,by decide,fun i k z => (uncons_bit i k z false []).bind (q := takeByte)
        ((cons_bit i k z false []).map (fun _ => (none : Token)))⟩
    | cons b w =>
      refine ⟨19,by decide,?_⟩
      intro i k z
      have body := (received (Codec.byte.encode b) (input w) i k z).map
        (fun x => some (Codec.byte.decode x))
      rw [Codec.byte.roundtrip] at body
      have eq : input (b::w) = true :: (List.ofFn (Codec.byte.encode b) ++ input w) := by
        simp only [input,List.flatMap_cons,tagged,List.cons_append,List.append_assoc,
          Sources.octet,Openings.byte,Serial.unpack]
      rw [eq]
      exact (uncons_bit i k z true _).bind (q := takeByte) body
  · rw [if_neg h,if_neg h,if_neg h]
    exact ⟨1,by decide,fun _ _ _ => given _ _⟩

theorem shorter (q : Global.State) (w : Stdin) :
    (input (suffix (Row.ofInput q w).move w)).length ≤ (input w).length := by
  unfold suffix
  split
  · cases w <;> simp [input]
  · exact le_rfl

end Uxn.ZK.Proof.Tracing

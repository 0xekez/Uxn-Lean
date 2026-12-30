import ZKVM.Proof.OracleMachine.Program
import ZKVM.Proof.Protocol.Dispatch

/-! Length-prefix an arbitrary statement in linear time, including
statements longer than the polynomial bound on the proof itself. -/
namespace Uxn.ZK.Proof.Stream
open Compiler Compute

namespace Size
open Compiler.Routine

private def count := scan fun _ => (cons true).onStacks swapWork

private theorem counted (i k w : Bits) (x : Bits) (m : Nat) :
    count.Acts ⟨frame x ++ i,k,frame (unary m) ++ w⟩ (4*x.length+3) ()
      ⟨i,k,frame (unary (x.length+m)) ++ w⟩ := by
  induction x generalizing m with
  | nil => rw [List.length_nil,Nat.zero_add m]; exact scan_nil _ _ _ _
  | cons b x ih =>
    rw [List.length_cons,show x.length+1+m = x.length+(m+1) by omega,
      show 4*(x.length+1)+3 = 2+2+(4*x.length+3) by omega]
    exact scan_bit _ _ _ _ (x := x) (b := b)
      ((cons_bit w k (frame x ++ i) true (unary m)).onStacks swapWork) (ih (m+1))

def measure := (((put false).onStacks swapWork).seq count).seq load

theorem measured (x : Bits) :
    measure.Carries (frame x) (1+(4*x.length+3)+(8*x.length+8)) (frame (unary x.length)) := by
  intro i k w
  have last := loaded i k w (unary x.length)
  rw [unary_length] at last
  exact (((put_bit w k (frame x ++ i) false).onStacks swapWork).seq (counted i k w x 0)).seq last

end Size

variable {I : Type} {e : Source I} {x : I → Bits} {n : I → Nat}

theorem Produces.length (h : Produces e x) :
    Produces e (fun i => unary (x i).length) := by
  have len := h.fits
  refine h.apply _ ?_ fun _ => Size.measured _
  with_reducible
    repeat' first | assumption | apply Fits.const | apply Fits.add | apply Fits.left (Poly.const _)

theorem Counter.code (h : Counter e n) : Produces e (fun i => Code.bits (n i)) :=
  h.read.append (Produces.const _ [false])

theorem Produces.sized (h : Produces e x) :
    Produces e (fun i => Protocol.sized (x i)) :=
  (h.length.append (const _ [false])).append h

theorem Produces.frame (h : Produces e x) : Produces e (fun i => Compiler.frame (x i)) :=
  (h.pair (const _ [])).congr fun _ => List.append_nil _

end Uxn.ZK.Proof.Stream

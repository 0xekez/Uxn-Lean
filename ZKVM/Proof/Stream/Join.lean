import ZKVM.Proof.Stream.Data

/-! Concatenation visits just the prefix once the two frames are adjacent. -/
namespace Uxn.ZK.Proof.Compiler.Routine
open private reverseAcc from ZKVM.Proof.Stack.Scan
variable (i k w x y : Bits)

def emit := (scan (fun b => (cons b).toKey)).onStacks swapAux

theorem emitted : emit.Acts ⟨frame x ++ i,k,frame y ++ w⟩ (4*x.length+3) ()
    ⟨i,k,frame (x.reverse ++ y) ++ w⟩ :=
  (reverseAcc i w k x y).onStacks swapAux

def recover := reverse.onStacks (swapWork.trans swapKey)

theorem recovered : recover.Acts ⟨i,k,frame x.reverse ++ w⟩ (4*x.length+4) ()
    ⟨frame x ++ i,k,w⟩ := by
  simpa only [List.reverse_reverse,List.length_reverse] using!
    (reversed w i k x.reverse).onStacks (swapWork.trans swapKey)

def concat := reverse.seq ((scan (fun b => (cons b).toKey)).onStacks swapKey)

theorem concatenated :
    concat.Acts ⟨frame x ++ (frame y ++ i),k,w⟩ (8*x.length+7) () ⟨frame (x++y) ++ i,k,w⟩ := by
  have h := (reverseAcc k i w x.reverse y).onStacks swapKey
  rw [List.length_reverse,List.reverse_reverse] at h
  rw [show 8*x.length+7 = 4*x.length+4+(4*x.length+3) by omega]
  exact (reversed _ _ _ x).seq h

theorem merged : (separate.seq concat).Carries (frame (pair x y))
    (10*x.length+8+(8*x.length+7)) (frame (x++y)) :=
  fun i k w => (separate_pair i k w x y).seq (concatenated i k w x y)

theorem flipped : (reverse.seq (load.onStacks swapAux)).Carries (frame x)
    (4*x.length+4+(8*x.length+8)) (frame x.reverse) := by
  intro i k w
  have h := (loaded i w k x.reverse).onStacks swapAux
  rw [List.length_reverse] at h
  exact (reversed i k w x).seq h

end Uxn.ZK.Proof.Compiler.Routine

namespace Uxn.ZK.Proof.Stream
open Compute Compiler
variable {I : Type} {e : Source I} {x y : I → Bits}

theorem Produces.append (a : Produces e x) (b : Produces e y) :
    Produces e (fun i => x i ++ y i) := by
  have l := a.fits
  refine (a.pair b).apply _ ?_ (fun _ => Routine.merged _ _)
  with_reducible
    repeat' first | assumption | apply Fits.const | apply Fits.add | apply Fits.left (Poly.const _)

theorem Produces.reverse (a : Produces e x) : Produces e (fun i => (x i).reverse) := by
  have l := a.fits
  refine a.apply _ ?_ (fun _ => Routine.flipped _)
  with_reducible
    repeat' first | assumption | apply Fits.const | apply Fits.add | apply Fits.left (Poly.const _)

theorem Produces.cons (a : Produces e x) (z : Bool) : Produces e (fun i => z :: x i) :=
  a.apply (Routine.cons z) (Fits.const 2) fun i j k w => Routine.cons_bit j k w z (x i)

end Uxn.ZK.Proof.Stream

import ZKVM.Proof.SignalMachine.Writes

/-! A parser reads a prefix of a framed input and emits to a reversed
buffer. It may use arbitrarily nested counters on the remaining stack. -/
namespace Uxn.ZK.Proof.Compiler.Routine
open Compute

def Reads (p : Routine Unit) (x : Bits) (n : Nat) (y : Bits) :=
  ∀ r z i k w, p.Acts ⟨frame (x ++ r) ++ i,k,frame z ++ w⟩ n ()
    ⟨frame r ++ i,k,frame (y.reverse ++ z) ++ w⟩

variable {p q : Routine Unit} {x y s t : Bits} {a b : Nat}

theorem Reads.seq (h : Reads p x a y) (l : Reads q s b t) :
    Reads (p.seq q) (x ++ s) (a+b) (y ++ t) := by
  intro r z i k w
  rw [List.append_assoc,List.reverse_append,List.append_assoc]
  exact (h (s ++ r) z i k w).seq (l r _ i k w)

def splitAtEnd (p : Routine Unit) :=
  (((put false).onStacks swapWork).seq p).seq (recover.seq join)

theorem Reads.split (h : Reads p x a y) (r : Bits) :
    p.splitAtEnd.Carries (frame (x ++ r)) (1+a+(4*y.length+4+(10*y.length+9))) (frame (pair y r)) := by
  intro i k w
  have step := h r [] i k w
  rw [List.append_nil] at step
  exact ((put_bit w k _ false).onStacks swapWork |>.seq step).seq
    ((recovered (frame r ++ i) k w y).seq (joined i k w y r))

def send (b : Bool) := (cons b).onStacks swapWork

theorem sent (i k w : Bits) (b : Bool) (z : Bits) :
    (send b).Acts ⟨i,k,frame z ++ w⟩ 2 () ⟨i,k,frame (b::z) ++ w⟩ :=
  (cons_bit w k i b z).onStacks swapWork

def say : Bits → Routine Unit
  | [] => give ()
  | b::bs => (send b).seq (say bs)

theorem said (x : Bits) : Reads (say x) [] (2*x.length+1) x := by
  intro r z i k w
  induction x generalizing z with
  | nil => exact given _ _
  | cons b x ih =>
    rw [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
      show 2*(x.length+1)+1 = 2+(2*x.length+1) by omega]
    exact (sent _ k w b z).seq (ih (b::z))

def relay (code : Bool → Bits) := uncons.bind fun b => say (code (b.getD false))

theorem relayed (code : Bool → Bits) (b : Bool) :
    Reads (relay code) [b] (2+(2*(code b).length+1)) (code b) :=
  fun r z i k w => (uncons_bit i k (frame z ++ w) b r).bind
    (q := fun b : Option Bool => say (code (b.getD false))) (said (code b) r z i k w)

def field (code : Bool → Bits) : Nat → Routine Unit
  | 0 => give ()
  | n+1 => (relay code).seq (field code n)

theorem readField (code : Bool → Bits) (x : Bits) :
    Reads (field code x.length) x (3*x.length+2*(x.flatMap code).length+1) (x.flatMap code) := by
  induction x with
  | nil => exact fun _ _ _ _ _ => given _ _
  | cons b x ih =>
    rw [List.length_cons,List.flatMap_cons,List.length_append,
      show 3*(x.length+1)+2*((code b).length+(x.flatMap code).length)+1 =
        2+(2*(code b).length+1)+(3*x.length+2*(x.flatMap code).length+1) by omega]
    exact (relayed code b).seq ih

end Uxn.ZK.Proof.Compiler.Routine

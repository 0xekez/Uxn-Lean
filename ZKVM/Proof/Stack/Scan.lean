import ZKVM.Proof.Stack.Cell
import Mathlib.Data.Fintype.Option

/-!
Visit a string in order, removing its end marker. The body has
access to all three stacks after each bit has been removed.
-/
namespace Uxn.ZK.Proof.Compiler.Routine

private def more (p : Bool → Routine Unit) : Option Bool → Routine (Unit ⊕ Unit)
  | none => give (.inr ())
  | some b => (p b).map (fun _ => .inl ())

private def body (p : Bool → Routine Unit) (_ : Unit) := uncons.bind (more p)

def scan (p : Bool → Routine Unit) := loop (body p) ()

variable (p : Bool → Routine Unit) (i k w : Bits)

theorem scan_nil : (scan p).Acts ⟨frame [] ++ i,k,w⟩ 3 () ⟨i,k,w⟩ :=
  Acts.stop (body := body p) (a := ())
    ((uncons_nil i k w).bind (q := more p) (given _ (.inr () : Unit ⊕ Unit)))

theorem scan_bit {b : Bool} {x : Bits} {s t : Store} {n m : Nat}
    (first : (p b).Acts ⟨frame x ++ i,k,w⟩ n () s)
    (rest : (scan p).Acts s m () t) :
    (scan p).Acts ⟨frame (b::x) ++ i,k,w⟩ (2+n+m) () t :=
  Acts.again (body := body p) (a := ())
    ((uncons_bit i k w b x).bind (q := more p) (first.map (fun _ => (.inl () : Unit ⊕ Unit)))) rest

def erase := scan (fun _ => give ())

theorem erased (x : Bits) : erase.Acts ⟨frame x ++ i,k,w⟩ (3*x.length+3) () ⟨i,k,w⟩ := by
  induction x with
  | nil => exact scan_nil _ _ _ _
  | cons b x ih =>
    rw [List.length_cons,show 3*(x.length+1)+3 = 2+1+(3*x.length+3) by omega]
    exact scan_bit _ _ _ _ (given _ ()) ih

def toKey (p : Routine Unit) := p.onStacks swapKey

theorem Acts.key {p : Routine Unit} {i j k w : Bits} {n : Nat}
    (h : p.Acts ⟨i,k,w⟩ n () ⟨j,k,w⟩) : p.toKey.Acts ⟨k,i,w⟩ n () ⟨k,j,w⟩ :=
  h.onStacks swapKey

def reverse := (put false).toKey.seq (scan (fun b => (cons b).toKey))

private theorem reverseAcc (x y : Bits) :
    (scan (fun b => (cons b).toKey)).Acts ⟨frame x ++ i,frame y ++ k,w⟩ (4*x.length+3) ()
      ⟨i,frame (x.reverse ++ y) ++ k,w⟩ := by
  induction x generalizing y with
  | nil => exact scan_nil _ _ _ _
  | cons b x ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 4*(x.length+1)+3 = 2+2+(4*x.length+3) by omega]
    exact scan_bit _ i _ w (b := b) (x := x)
      (cons_bit k (frame x ++ i) w b y).key (ih (b::y))

theorem reversed (x : Bits) :
    reverse.Acts ⟨frame x ++ i,k,w⟩ (4*x.length+4) () ⟨i,frame x.reverse ++ k,w⟩ := by
  have h := (put_bit k (frame x ++ i) w false).key.seq (reverseAcc i k w x [])
  rw [List.append_nil,show 1+(4*x.length+3) = 4*x.length+4 by omega] at h
  exact h

end Uxn.ZK.Proof.Compiler.Routine

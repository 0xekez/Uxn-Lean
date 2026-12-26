import ZKVM.Proof.DrawMachine.Program
import ZKVM.Proof.SourceMachine.Parse

/-!
A deterministic pass consumes a reserved tape. Literal template
entries require no entropy. The suffix left after filling the last
hole is erased before any oracle operations.
-/
namespace Uxn.ZK.Proof.Executable
open Compiler Compiler.Routine Drawing Uxn.ZK.Proof.Stream Compute

def tape (r : Coins) (a n : Nat) := List.ofFn fun j : Fin n => r (a+j.val)

@[simp] theorem tape_length (r : Coins) (a n : Nat) : (tape r a n).length = n :=
  List.length_ofFn

theorem tape_cons (r : Coins) (a n : Nat) :
    tape r a (n+1) = r a :: tape r (a+1) n := by
  simp [tape,List.ofFn_succ,Nat.add_assoc,Nat.add_comm 1]

theorem needed (p : Plan) : need p ≤ p.length := by
  induction p with
  | nil => exact le_rfl
  | cons x p ih => cases x <;> simp only [need,List.length_cons] <;> omega

namespace Fill

private def emit (b : Option Bool) : Routine (Unit ⊕ Unit) :=
  (send (b.getD false)).map (fun _ => .inl ())

private def choose (tag : Bool) (b : Option Bool) :=
  if tag then ((give ()).seq (give ())).bind fun _ => emit b else uncons.bind emit

private def route : Option Bool → Routine (Unit ⊕ Unit)
  | none => give (.inr ())
  | some tag => (uncons.onStacks swapKey).bind (choose tag)

private def step (_ : Unit) := (uncons.onStacks swapKey).bind route

private theorem scan (i k w : Bits) (p : Plan) (r : Coins) (z : Bits) (a n : Nat)
    (le : need p ≤ n) :
    (loop step ()).Acts
      ⟨frame (tape r a n) ++ i,frame (code p) ++ k,frame z ++ w⟩ (8*p.length+3) ()
      ⟨frame (tape r (a+need p) (n-need p)) ++ i,k,
        frame ((read r p a).reverse ++ z) ++ w⟩ := by
  induction p generalizing a n z with
  | nil =>
    exact Acts.stop (body := step) (a := ())
      (((uncons_nil k (frame (tape r a n) ++ i) (frame z ++ w)).onStacks swapKey).bind
        (q := route) (given _ (.inr () : Unit ⊕ Unit)))
  | cons x p ih =>
    have tag := (uncons_bit k (frame (tape r a n) ++ i) (frame z ++ w)
      x.isSome (x.getD false :: code p)).onStacks swapKey
    have bit := (uncons_bit k (frame (tape r a n) ++ i) (frame z ++ w)
      (x.getD false) (code p)).onStacks swapKey
    rw [List.length_cons,show 8*(p.length+1)+3 = 2+(2+(2+2))+(8*p.length+3) by omega]
    cases x with
    | some b =>
      rw [Drawing.read,List.reverse_cons,List.append_assoc,List.singleton_append]
      have out := (sent (frame (tape r a n) ++ i) (frame (code p) ++ k) w b z).map
        (fun _ => (.inl () : Unit ⊕ Unit))
      have hold := (given ⟨frame (tape r a n) ++ i,frame (code p) ++ k,frame z ++ w⟩ ()).seq
        (given _ ())
      exact Acts.again (body := step) (a := ()) (x := ())
        (tag.bind (q := route) (bit.bind (q := choose true)
          (hold.bind (q := fun _ => emit (some b)) out))) (ih _ _ _ le)
    | none =>
      rw [need] at le
      cases n with
      | zero => omega
      | succ n =>
        rw [tape_cons] at tag bit
        rw [tape_cons,Drawing.read,List.reverse_cons,List.append_assoc,List.singleton_append,need,
          ← Nat.add_assoc a 1 (need p),show n+1-(1+need p) = n-need p by omega]
        have use := uncons_bit i (frame (code p) ++ k) (frame z ++ w) (r a) (tape r (a+1) n)
        have out := (sent (frame (tape r (a+1) n) ++ i) (frame (code p) ++ k) w (r a) z).map
          (fun _ => (.inl () : Unit ⊕ Unit))
        exact Acts.again (body := step) (a := ()) (x := ())
          (tag.bind (q := route) (bit.bind (q := choose false) (use.bind (q := emit) out)))
          (ih (r a :: z) (a+1) n (by omega))

def prepare := (separate.seq (save.onStacks swapAux)).seq ((put false).onStacks swapWork)
def program := ((prepare.seq (loop step ())).seq erase).seq recover

def cost (p : Plan) (n : Nat) := 10*(code p).length+8+(8*(code p).length+8)+1+
  (8*p.length+3)+(3*(n-need p)+3)+(4*p.length+4)

theorem carries (p : Plan) (r : Coins) (n : Nat) (le : need p ≤ n) :
    program.Carries (frame (pair (code p) (tape r 0 n))) (cost p n) (frame (read r p 0)) := by
  intro i k w
  have first := separate_pair i k w (code p) (tape r 0 n)
  have move := (saved (frame (tape r 0 n) ++ i) w k (code p)).onStacks swapAux
  have init := (put_bit w (frame (code p) ++ k) (frame (tape r 0 n) ++ i) false).onStacks swapWork
  have pass := scan i k w p r [] 0 n le
  rw [List.append_nil] at pass
  have drop := erased i k (frame (read r p 0).reverse ++ w) (tape r (0+need p) (n-need p))
  rw [tape_length] at drop
  have finish := recovered i k w (read r p 0)
  rw [read_length] at finish
  exact (((((first.seq move).seq init).seq pass).seq drop).seq finish)

theorem provided {I : Type} {e : Source I} {p : I → Plan} {r : I → Coins} {n : I → Nat}
    (plan : Written e p) (bits : Stream.Produces e (fun i => tape (r i) 0 (n i)))
    (le : ∀ i, need (p i) ≤ n i) :
    Stream.Produces e (fun i => read (r i) (p i) 0) := by
  have left := plan.length
  have size := Stream.Produces.fits plan
  have total : Fits e.toClock n := by simpa only [tape_length] using bits.fits
  have rest : Fits e.toClock (fun i => n i - need (p i)) := total.mono (fun _ => Nat.sub_le ..)
  refine (Stream.Produces.pair plan bits).apply program (t := fun i => cost (p i) (n i))
    ?_ (fun i => carries _ _ _ (le i))
  unfold cost
  with_reducible
    repeat' first | assumption | apply Fits.const | apply Fits.add | apply Fits.left (Poly.const _)

end Fill
end Uxn.ZK.Proof.Executable

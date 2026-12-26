import ZKVM.Proof.Stream.Port

/-!
The machine keeps two frames on the input stack, the accumulator
and the unread records. It emits backwards on the work stack and
reverses that stack once on exit. The key stack is free for the
procedure processing the current record.
-/
namespace Uxn.ZK.Proof.Stream
open Compiler

def records (xs : List Bits) := xs.flatMap frame

@[simp] theorem records_nil : records [] = [] := rfl

@[simp] theorem records_cons (x : Bits) (xs : List Bits) :
    records (x::xs) = pair x (records xs) := rfl

namespace Scan
open Compiler.Routine

private def test := move (fun h => ((h .io).getD false,fun _ => .keep))

private theorem peek (i k w : Bits) : test.Acts ⟨i,k,w⟩ 1 (i.head?.getD false) ⟨i,k,w⟩ :=
  moved (fun h => ((h .io).getD false,fun _ => .keep)) _

private def takeRow (p : Routine Unit) :=
  (((separate.seq load).seq join).seq p).seq (separate.seq emit)

private def finish := (((pop.map (fun _ => ())).seq load).seq recover).seq join

private def branch (p : Routine Unit) : Bool → Routine (Unit ⊕ Unit)
  | true => (takeRow p).map (fun _ => .inl ())
  | false => finish.map (fun _ => .inr ())

def body (p : Routine Unit) (_ : Unit) := save.seq (test.bind (branch p))

def setup := separate.seq ((put false).onStacks swapWork)

def scan (p : Routine Unit) := setup.seq (loop (body p) ())

def initial (s : Bits) := 10*s.length+8+1

def final (s out : Bits) :=
  8*s.length+8+(1+(1+(8*s.length+8)+(4*out.length+4)+(10*out.length+9)))

def charge (s x y : Bits) (n : Nat) :=
  8*s.length+8+(1+(10*x.length+8+(8*s.length+8)+(10*s.length+9)+n+
    ((10*y.length+8)+(4*y.length+3))))

variable {p : Routine Unit} {v : Port} {g h : Oracle} {s t x y : Bits} {n : Nat}
  (i : Bits) (w : Bits) (out : Bits)

theorem start (v : Port) (g : Oracle) (s data : Bits) :
    Moves v setup (frame (pair s data) ++ i) w g (initial s) ()
      (frame s ++ (frame data ++ i)) (frame [] ++ w) g := by
  apply Moves.pure
  exact (separate_pair i v.key w s data).seq ((put_bit w _ _ false).onStacks swapWork)

theorem done (v : Port) (g : Oracle) (s : Bits) :
    Moves v (body p ()) (frame s ++ (frame [] ++ i)) (frame out.reverse ++ w) g
      (final s out) (.inr ()) (frame (pair out s) ++ i) w g := by
  apply Moves.pure
  have a := (pop_bit i v.key (frame s ++ (frame out.reverse ++ w)) false).map (fun _ => ())
  have b := (a.seq (loaded i v.key _ s)).seq (recovered _ v.key w out)
  have c := (b.seq (joined i v.key w out s)).map (fun _ => (.inr () : Unit ⊕ Unit))
  exact (saved _ v.key _ s).seq ((peek (frame [] ++ i) _ _).bind (q := branch p) c)

theorem more (tail : Bits) (step : Sends v p (pair s x) g n (pair y t) h) :
    Moves v (body p ()) (frame s ++ (frame (pair x tail) ++ i)) (frame out.reverse ++ w) g
      (charge s x y n) (.inl ()) (frame t ++ (frame tail ++ i))
      (frame (out++y).reverse ++ w) h := by
  rw [List.reverse_append]
  have a := ((separate_pair i v.key (frame s ++ (frame out.reverse ++ w)) x tail).seq
    (loaded _ _ _ s)).seq (joined (frame tail ++ i) _ _ s x)
  have b := (Moves.pure v g a).seq (step (frame tail ++ i) (frame out.reverse ++ w))
  have c := (separate_pair (frame tail ++ i) v.key (frame out.reverse ++ w) y t).seq
    (emitted _ _ w y out.reverse)
  have d := (b.seq (Moves.pure v h c)).map (fun _ => (.inl () : Unit ⊕ Unit))
  have observe := Moves.pure v g (peek (frame (pair x tail) ++ i) v.key
    (frame s ++ (frame out.reverse ++ w)))
  rw [show ((frame (pair x tail) ++ i).head?).getD false = true by cases x <;> rfl] at observe
  exact (Moves.pure v g (saved _ v.key _ s)).seq (observe.bind (next := branch p) d)

end Scan
end Uxn.ZK.Proof.Stream

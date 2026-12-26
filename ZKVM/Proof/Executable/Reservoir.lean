import ZKVM.Proof.Executable.Timing
import ZKVM.Proof.SourceMachine.Parse

/-!
Store random bits in reverse order on the work stack. At level d+1
the first action is the entire level d program, with no setup tick.
Only then does the controller copy the header to the key stack and
execute one more level d program for each header bit.
-/
namespace Uxn.ZK.Proof.Executable
open Compiler Compiler.Routine

namespace Reservoir

def Collect (p : Program) (a : Timing) (i k i' k' : Bits) :=
  ∀ r z g, p.Runs .readOnly ⟨⟨i,k,frame z⟩,r,g⟩ a.ticks ()
    ⟨⟨i',k',frame ((a.read r).reverse ++ z)⟩,advance a.ticks r,g⟩

variable {p q : Program} {a b : Timing} {i j l k v u : Bits}

theorem Collect.seq (left : Collect p a i k j v) (right : Collect q b j v l u) :
    Collect (p.seq q) (a.thenDo b) i k l u := by
  intro r z g
  rw [Timing.append,List.reverse_append,List.append_assoc]
  simp only [Timing.thenDo,advance_add]
  exact (left r z g).seq (right _ _ g)

theorem deterministic {f : Routine Unit} {n : Nat}
    (act : ∀ w, f.Acts ⟨i,k,w⟩ n () ⟨j,v,w⟩) :
    Collect f.run (Timing.wait n) i k j v := fun r z g => (act (frame z)).runs .readOnly r g

private def store (b : Bool) := (send b).run.map (fun _ => (.inl () : Unit ⊕ Unit))

private def draw : Option Bool → Block (Unit ⊕ Unit)
  | none => (give (.inr ())).run
  | some _ => Block.coin.bind store

private def toss (_ : Unit) := uncons.run.bind draw

theorem scanned (x i k : Bits) :
    Collect (Block.loop toss ()) (Timing.scan x.length) (frame x ++ i) k i k := by
  induction x with
  | nil =>
    intro r z g
    rw [show (Timing.scan [].length).ticks = 2+1 by rfl,advance_add]
    exact Block.Runs.stop (body := toss)
      (((uncons_nil i k (frame z)).runs .readOnly r g).bind (q := draw)
        ((given _ (.inr () : Unit ⊕ Unit)).runs .readOnly (advance 2 r) g))
  | cons b x ih =>
    intro r z g
    have drop := (uncons_bit i k (frame z) b x).runs .readOnly r g
    have flip := Block.toss .readOnly ⟨frame x ++ i,k,frame z⟩ (advance 2 r) g
    have push := sent (frame x ++ i) k [] (r 2) z
    simp only [List.append_nil] at push
    have first := drop.bind (q := draw) (flip.bind (q := store)
      ((push.runs .readOnly (advance 1 (advance 2 r)) g).map (fun _ => (.inl () : Unit ⊕ Unit))))
    have eq : (Timing.scan (x.length+1)).read r =
        r 2 :: (Timing.scan x.length).read (advance 5 r) := by
      simp only [Timing.read,Timing.scan,List.ofFn_succ,Fin.val_zero,Fin.val_succ,advance]
      simp [Nat.mul_succ,Nat.add_comm,Nat.add_left_comm]
    rw [List.length_cons,eq,List.reverse_cons,List.append_assoc,List.singleton_append,
      show (Timing.scan (x.length+1)).ticks = 5+(Timing.scan x.length).ticks by
        simp only [Timing.scan]; omega,advance_add]
    simp only [← advance_add] at first
    exact Block.Runs.again (body := toss) first (ih (advance 5 r) (r 2 :: z) g)

def initial := copy.run.seq (Block.loop toss ())

theorem firstBatch (x k : Bits) :
    Collect initial (Timing.batch x.length) (frame x) k (frame x) k := by
  refine Collect.seq (deterministic ?_) (scanned x (frame x) k)
  intro w
  simpa only [List.append_nil] using! copied [] k w x

def counter := (copy.seq first).seq Routine.reverse

theorem prepare (x y k : Bits) :
    Collect counter.run (Timing.wait (Timing.setup x.length y.length))
      (frame (pair x y)) k (frame (pair x y)) (frame x.reverse ++ k) := by
  apply deterministic
  intro w
  have h := ((copied [] k w (pair x y)).seq (first_cost x y _ _ _)).seq
    (reversed _ k w x)
  simpa only [List.append_nil,pair_length,Timing.setup,Timing.width] using! h

private def route (p : Program) : Option Bool → Block (Unit ⊕ Unit)
  | none => (give (.inr ())).run
  | some _ => p.map (fun _ => .inl ())

private def cycleBody (p : Program) (_ : Unit) := (uncons.onStacks swapKey).run.bind (route p)

theorem repeated (ok : ∀ k, Collect p a i k i k) (x k : Bits) :
    Collect (Block.loop (cycleBody p) ()) (Timing.reps a x.length) i (frame x ++ k) i k := by
  induction x with
  | nil =>
    intro r z g
    rw [List.length_nil,Timing.reps_zero,Timing.pause]
    rw [show (Timing.wait 3).ticks = 2+1 by rfl,advance_add]
    exact Block.Runs.stop (body := cycleBody p)
      ((((uncons_nil k i (frame z)).onStacks swapKey).runs .readOnly r g).bind (q := route p)
        ((given _ (.inr () : Unit ⊕ Unit)).runs .readOnly (advance 2 r) g))
  | cons b x ih =>
    intro r z g
    have drop := ((uncons_bit k i (frame z) b x).onStacks swapKey).runs .readOnly r g
    have next := ok (frame x ++ k) (advance 2 r) z g
    have first := drop.bind (q := route p) (next.map (fun _ => (.inl () : Unit ⊕ Unit)))
    rw [List.length_cons,Timing.reps_succ,Timing.append,Timing.append,Timing.pause,List.nil_append,
      List.reverse_append,List.append_assoc]
    simp only [Timing.thenDo,Timing.wait,advance_add]
    exact Block.Runs.again (body := cycleBody p) first (ih _ _ g)

def program : Nat → Program
  | 0 => initial
  | d+1 =>
    let p := program d
    p.seq (counter.run.seq (Block.loop (cycleBody p) ()))

theorem generated (d : Nat) (x y : Bits) :
    ∀ k, Collect (program d) (Timing.blocks x.length y.length d)
      (frame (pair x y)) k (frame (pair x y)) k := by
  induction d with
  | zero =>
    intro k
    simpa only [program,Timing.blocks,Timing.width,pair_length] using! firstBatch (pair x y) k
  | succ d ih =>
    intro k
    have loop := repeated ih x.reverse k
    rw [List.length_reverse] at loop
    exact (ih k).seq ((prepare x y k).seq loop)

end Reservoir
end Uxn.ZK.Proof.Executable

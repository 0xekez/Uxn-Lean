import ZKVM.Proof.DrawMachine.Template

/-! The tick at which a hole is filled is independent of all coin values. -/
namespace Uxn.ZK.Proof.Drawing
open Compiler Compiler.Routine

def tick : Plan → Nat → Nat
  | [], i => i
  | some _ :: p, i => 7 + tick p i
  | none :: _, 0 => 4
  | none :: p, i+1 => 7 + tick p i

theorem distinct (p : Plan) : Function.Injective (tick p) := by
  induction p with
  | nil => exact fun _ _ eq => eq
  | cons x p ih =>
    intro i j eq
    cases x with
    | some b => exact ih (Nat.add_left_cancel eq)
    | none =>
      cases i <;> cases j <;> simp only [tick] at eq
      · rfl
      · omega
      · omega
      · exact congrArg Nat.succ (ih (Nat.add_left_cancel eq))

private def emit (tag bit fresh : Bool) : Block (Unit ⊕ Unit) :=
  (cons (if tag then bit else fresh)).toKey.run.map (fun _ => .inl ())

private def sample (tag : Bool) (bit : Option Bool) :=
  Block.coin.bind (emit tag (bit.getD false))

private def dispatch : Option Bool → Block (Unit ⊕ Unit)
  | none => (give (.inr ())).run
  | some tag => uncons.run.bind (sample tag)

private def step (_ : Unit) := uncons.run.bind dispatch

variable (m : Cost.Access) (i k w : Bits) (g : Oracle)

private theorem next (p : Plan) (x : Option Bool) (r : Coins) (z : Bits) :
    (step ()).Runs m ⟨⟨frame (code (x::p)) ++ i,frame z ++ k,w⟩,r,g⟩ 7 (.inl ())
      ⟨⟨frame (code p) ++ i,frame (x.getD (r 4) :: z) ++ k,w⟩,advance 7 r,g⟩ := by
  have t := (uncons_bit i (frame z ++ k) w x.isSome (x.getD false :: code p)).runs m r g
  have v := (uncons_bit i (frame z ++ k) w (x.getD false) (code p)).runs m (advance 2 r) g
  have c := Block.toss m ⟨frame (code p) ++ i,frame z ++ k,w⟩ (advance 2 (advance 2 r)) g
  have u := (cons_bit k (frame (code p) ++ i) w (x.getD (r 4)) z).key.runs m
    (advance 1 (advance 2 (advance 2 r))) g
  simp only [← advance_add] at *
  cases x <;> exact t.bind (q := dispatch) (v.bind (q := sample _)
    (c.bind (q := emit _ _) (u.map (fun _ => (.inl () : Unit ⊕ Unit)))))

private theorem scan (p : Plan) (s : Coins) (a : Nat) (r : Coins) (z : Bits)
    (same : ∀ j, j < need p → r (tick p j) = s (a+j)) :
    (Block.loop step ()).Runs m ⟨⟨frame (code p) ++ i,frame z ++ k,w⟩,r,g⟩
      (7*p.length+3) ()
      ⟨⟨i,frame ((read s p a).reverse ++ z) ++ k,w⟩,advance (7*p.length+3) r,g⟩ := by
  induction p generalizing a r z with
  | nil =>
    rw [show 7*([] : Plan).length+3 = 2+1 from rfl,advance_add]
    exact Block.Runs.stop (body := step)
      (((uncons_nil i (frame z ++ k) w).runs m r g).bind (q := dispatch)
        ((given _ (.inr () : Unit ⊕ Unit)).runs m (advance 2 r) g))
  | cons x p ih =>
    have move := next m i k w g p x r z
    rw [List.length_cons,show 7*(p.length+1)+3 = 7+(7*p.length+3) by omega,advance_add]
    cases x with
    | some b =>
      rw [read,List.reverse_cons,List.append_assoc,List.singleton_append]
      exact Block.Runs.again (body := step) move
        (ih a (advance 7 r) (b::z) (fun j hj => same j hj))
    | none =>
      have first := same 0 (by rw [need]; omega)
      simp only [tick,Nat.add_zero] at first
      rw [read,List.reverse_cons,List.append_assoc,List.singleton_append,← first]
      refine Block.Runs.again (body := step) move (ih (a+1) (advance 7 r) (r 4::z) ?_)
      intro j hj
      rw [show a+1+j = a+(j+1) by omega]
      exact same (j+1) (by rw [need]; omega)

def draw := ((put false).toKey.run.seq (Block.loop step ())).seq
  (Routine.reverse.onStacks swapKey).run

theorem draws (p : Plan) (s r : Coins)
    (same : ∀ j, j < need p → r (1+tick p j) = s j) :
    draw.Runs m ⟨⟨frame (code p) ++ i,k,w⟩,r,g⟩ (11*p.length+8) ()
      ⟨⟨frame (read s p 0) ++ i,k,w⟩,advance (11*p.length+8) r,g⟩ := by
  have start := (put_bit k (frame (code p) ++ i) w false).key.runs m r g
  have pass := scan m i k w g p s 0 (advance 1 r) []
    (fun j lt => by rw [Nat.zero_add]; exact same j lt)
  rw [List.append_nil] at pass
  have finish := ((reversed k i w (read s p 0).reverse).onStacks swapKey).runs m
    (advance (7*p.length+3) (advance 1 r)) g
  rw [List.length_reverse,List.reverse_reverse,read_length] at finish
  rw [show 11*p.length+8 = 1+(7*p.length+3)+(4*p.length+4) by omega,
    advance_add,advance_add 1 (7*p.length+3)]
  exact (start.seq pass).seq finish

end Uxn.ZK.Proof.Drawing

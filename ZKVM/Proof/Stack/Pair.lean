import ZKVM.Proof.Stack.Copy

/-! Form and separate tuples in time linear in the first member. -/
namespace Uxn.ZK.Proof.Compiler.Routine
variable (i k w : Bits)

private def encode (b : Bool) := (cons b).toKey.seq (cons true).toKey

private theorem encoded (x y : Bits) :
    (scan encode).Acts ⟨frame x ++ i,frame (false::y) ++ k,w⟩ (6*x.length+3) ()
      ⟨i,frame (pair x.reverse y) ++ k,w⟩ := by
  suffices ∀ z, (scan encode).Acts ⟨frame x ++ i,frame (pair z y) ++ k,w⟩ (6*x.length+3) ()
      ⟨i,frame (pair (x.reverse ++ z) y) ++ k,w⟩ by
    simpa only [List.append_nil] using! this []
  induction x with
  | nil => exact fun _ => scan_nil _ _ _ _
  | cons b x ih =>
    intro z
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 6*(x.length+1)+3 = 2+(2+2)+(6*x.length+3) by omega]
    exact scan_bit _ _ _ _ (b := b) (x := x)
      ((cons_bit k (frame x ++ i) w b (pair z y)).key.seq
        (cons_bit k (frame x ++ i) w true (b::pair z y)).key) (ih (b::z))

def join := (reverse.seq (cons false)).seq ((scan encode).onStacks swapKey)

theorem joined (x y : Bits) :
    join.Acts ⟨frame x ++ (frame y ++ i),k,w⟩ (10*x.length+9) ()
      ⟨frame (pair x y) ++ i,k,w⟩ := by
  have last := (encoded k i w x.reverse y).onStacks swapKey
  rw [List.reverse_reverse,List.length_reverse] at last
  rw [show 10*x.length+9 = 4*x.length+4+2+(6*x.length+3) by omega]
  exact ((reversed _ _ _ x).seq (cons_bit i _ w false y)).seq last

private def readBit (b : Option Bool) : Routine (Unit ⊕ Unit) :=
  (cons (b.getD false)).toKey.map (fun _ => .inl ())

private def readTag : Option Bool → Routine (Unit ⊕ Unit)
  | some true => uncons.bind readBit
  | _ => give (.inr ())

private def step (_ : Unit) := uncons.bind readTag

private theorem separated (x y z : Bits) :
    (loop step ()).Acts ⟨frame (pair x y) ++ i,frame z ++ k,w⟩ (6*x.length+3) ()
      ⟨frame y ++ i,frame (x.reverse ++ z) ++ k,w⟩ := by
  induction x generalizing z with
  | nil =>
    exact Acts.stop (body := step) (a := ())
      ((uncons_bit i (frame z ++ k) w false y).bind (q := readTag)
        (given _ (.inr () : Unit ⊕ Unit)))
  | cons b x ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 6*(x.length+1)+3 = 2+(2+2)+(6*x.length+3) by omega]
    have put := (cons_bit k (frame (pair x y) ++ i) w b z).key.map
      (fun _ => (.inl () : Unit ⊕ Unit))
    have read := (uncons_bit i (frame z ++ k) w b (pair x y)).bind (q := readBit) put
    exact Acts.again (body := step) (a := ())
      ((uncons_bit i _ w true (b::pair x y)).bind (q := readTag) read) (ih (b::z))

def separate := ((put false).toKey.seq (loop step ())).seq (reverse.onStacks swapKey)

theorem separate_pair (x y : Bits) :
    separate.Acts ⟨frame (pair x y) ++ i,k,w⟩ (10*x.length+8) ()
      ⟨frame x ++ (frame y ++ i),k,w⟩ := by
  have middle := separated i k w x y []
  rw [List.append_nil] at middle
  have last := (reversed k (frame y ++ i) w x.reverse).onStacks swapKey
  rw [List.reverse_reverse,List.length_reverse] at last
  rw [show 10*x.length+8 = 1+(6*x.length+3)+(4*x.length+4) by omega]
  exact ((put_bit k _ w false).key.seq middle).seq last

end Uxn.ZK.Proof.Compiler.Routine

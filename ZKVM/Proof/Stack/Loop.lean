import ZKVM.Proof.Stack.Carry

/-! Case analysis and iteration on framed values. -/
namespace Uxn.ZK.Proof.Compiler.Routine

variable {x y z : Bits} {n m : Nat} {p q : Routine Unit}

def choose (f : Option Bool → Routine Unit) := uncons.bind f

theorem choose_nil {f : Option Bool → Routine Unit} (h : (f none).Carries [] n y) :
    (choose f).Carries (frame []) (2+n) y :=
  fun i k w => (uncons_nil i k w).bind (q := f) (h _ _ _)

theorem choose_bit {f : Option Bool → Routine Unit} {b : Bool}
    (h : (f (some b)).Carries (frame x) n y) :
    (choose f).Carries (frame (b::x)) (2+n) y :=
  fun i k w => (uncons_bit i k w b x).bind (q := f) (h _ _ _)

def branch (p q : Routine Unit) := choose (fun b => if b.getD false then p else q)

theorem branch_true (h : p.Carries (frame x) n y) (q : Routine Unit) :
    (p.branch q).Carries (frame (true::x)) (2+n) y :=
  choose_bit (f := fun b => if b.getD false then p else q) (b := true) h

theorem branch_false (p : Routine Unit) (h : q.Carries (frame x) n y) :
    (p.branch q).Carries (frame (false::x)) (2+n) y :=
  choose_bit (f := fun b => if b.getD false then p else q) (b := false) h

private def dispatch (b : Option Bool) : Unit ⊕ Unit :=
  if b.getD false then .inl () else .inr ()

private def round (p : Routine Unit) (_ : Unit) := p.seq (uncons.map dispatch)

def repeatUntil (p : Routine Unit) := loop (round p) ()

theorem Carries.finish (h : p.Carries (frame x) n (frame (false::y))) :
    p.repeatUntil.Carries (frame x) (n+2) (frame y) :=
  fun i k w => Acts.stop (body := round p) (a := ())
    ((h i k w).seq ((uncons_bit i k w false y).map dispatch))

theorem Carries.more (h : p.Carries (frame x) n (frame (true::y)))
    (rest : p.repeatUntil.Carries (frame y) m z) :
    p.repeatUntil.Carries (frame x) (n+2+m) z :=
  fun i k w => Acts.again (body := round p) (a := ()) (x := ())
    ((h i k w).seq ((uncons_bit i k w true y).map dispatch)) (rest i k w)

end Uxn.ZK.Proof.Compiler.Routine

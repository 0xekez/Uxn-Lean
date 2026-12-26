import ZKVM.Proof.Compiler.Routine

/-!
Internal strings use a tag before each bit and a single zero to
end the string. Adjacent strings can be traversed independently
without a counter. Outside the machine we retain Code.bits.
-/
namespace Uxn.ZK.Proof.Compiler

def frame : Bits → Bits
  | [] => [false]
  | x::xs => true :: x :: frame xs

@[simp] theorem frame_length (x : Bits) : (frame x).length = 2*x.length+1 := by
  induction x with
  | nil => rfl
  | cons b x ih => simp only [frame,List.length_cons,ih]; omega

def pair (x y : Bits) := frame x ++ y

@[simp] theorem pair_length (x y : Bits) :
    (pair x y).length = 2*x.length+1+y.length := by simp [pair]

def edits (i k w : Cost.Edit) : Edits
  | .io => i
  | .key => k
  | .work => w

def swapKey : Placement where
  toFun | .io => .key | .key => .io | .work => .work
  invFun | .io => .key | .key => .io | .work => .work
  left_inv i := by cases i <;> rfl
  right_inv i := by cases i <;> rfl

def swapWork : Placement where
  toFun | .io => .work | .key => .key | .work => .io
  invFun | .io => .work | .key => .key | .work => .io
  left_inv i := by cases i <;> rfl
  right_inv i := by cases i <;> rfl

def swapAux : Placement := (swapKey.trans swapWork).trans swapKey

namespace Routine
variable {A : Type} (i k w : Bits)

def give (a : A) : Routine A := move fun _ => (a,fun _ => .keep)

theorem given (s : Store) (a : A) : (give a).Acts s 1 a s :=
  moved (fun _ => (a,fun _ => .keep)) s

def put (b : Bool) : Routine Unit := move fun _ => ((),edits (.push b) .keep .keep)

theorem put_bit (b : Bool) : (put b).Acts ⟨i,k,w⟩ 1 () ⟨b::i,k,w⟩ :=
  moved (fun _ => ((),edits (.push b) .keep .keep)) _

def pop : Routine Bool := move fun h => ((h .io).getD false,edits .pop .keep .keep)

theorem pop_bit (b : Bool) : pop.Acts ⟨b::i,k,w⟩ 1 b ⟨i,k,w⟩ :=
  moved (fun h => ((h .io).getD false,edits .pop .keep .keep)) ⟨b::i,k,w⟩

def cons (b : Bool) := (put b).seq (put true)

theorem cons_bit (b : Bool) (x : Bits) :
    (cons b).Acts ⟨frame x ++ i,k,w⟩ 2 () ⟨frame (b::x) ++ i,k,w⟩ :=
  (put_bit _ _ _ b).seq (put_bit _ _ _ true)

def uncons : Routine (Option Bool) :=
  pop.bind fun tag => if tag then pop.map some else give none

theorem uncons_nil : uncons.Acts ⟨frame [] ++ i,k,w⟩ 2 none ⟨i,k,w⟩ :=
  Acts.bind (m := 1) (q := fun tag : Bool => if tag then pop.map some else give none)
    (pop_bit i k w false) (given _ none)

theorem uncons_bit (b : Bool) (x : Bits) :
    uncons.Acts ⟨frame (b::x) ++ i,k,w⟩ 2 (some b) ⟨frame x ++ i,k,w⟩ :=
  Acts.bind (m := 1) (q := fun tag : Bool => if tag then pop.map some else give none)
    (pop_bit (b::(frame x ++ i)) k w true) ((pop_bit (frame x ++ i) k w b).map some)

def push : Bits → Routine Unit
  | [] => give ()
  | b::xs => (push xs).seq (put b)

theorem pushed (x : Bits) : (push x).Acts ⟨i,k,w⟩ (x.length+1) () ⟨x ++ i,k,w⟩ := by
  induction x with
  | nil => exact given _ _
  | cons b x ih => exact ih.seq (put_bit _ _ _ b)

end Routine
end Uxn.ZK.Proof.Compiler

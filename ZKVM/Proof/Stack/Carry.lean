import ZKVM.Proof.Stack.Pair

/-!
A routine carrying x to y consumes a prefix of the IO stack.
It preserves the arbitrary suffix and both other stacks. All
tick counts here are exact, including the routing of arguments.
-/
namespace Uxn.ZK.Proof.Compiler.Routine

def Carries (p : Routine Unit) (x : Bits) (n : Nat) (y : Bits) :=
  ∀ i k w, p.Acts ⟨x ++ i,k,w⟩ n () ⟨y ++ i,k,w⟩

variable {p q : Routine Unit} {x y z : Bits} {n m : Nat}

theorem Carries.seq (a : p.Carries x n y) (b : q.Carries y m z) :
    (p.seq q).Carries x (n+m) z :=
  fun i k w => (a i k w).seq (b i k w)

theorem Carries.append (a : p.Carries x n y) (s : Bits) :
    p.Carries (x ++ s) n (y ++ s) := by
  intro i k w
  rw [List.append_assoc,List.append_assoc]
  exact a _ _ _

theorem Carries.cast (a : p.Carries x n y) {t : Nat} (eq : n = t) :
    p.Carries x t y := eq ▸ a

def constant (y : Bits) := erase.seq (push (frame y))

theorem constant_cost (x y : Bits) :
    (constant y).Carries (frame x) (3*x.length+3+(2*y.length+2)) (frame y) := by
  intro i k w
  have sent := pushed i k w (frame y)
  rw [frame_length] at sent
  exact (erased i k w x).seq sent

def product (p q : Routine Unit) :=
  ((((copy.seq p).seq save).seq q).seq load).seq join

theorem Carries.product (a : p.Carries (frame x) n (frame y)) (b : q.Carries (frame x) m (frame z)) :
    (p.product q).Carries (frame x) (14*x.length+12+n+(8*y.length+8)+m+(8*y.length+8)+
      (10*y.length+9)) (frame (pair y z)) := by
  intro i k w
  have left := ((copied i k w x).seq (a _ _ _)).seq (saved _ _ _ y)
  exact ((left.seq (b i k (frame y ++ w))).seq (loaded _ _ _ y)).seq (joined i k w y z)

def first := ((separate.seq save).seq erase).seq load
def second := separate.seq erase

theorem first_cost (x y : Bits) :
    first.Carries (frame (pair x y)) (10*x.length+8+(8*x.length+8)+(3*y.length+3)+
      (8*x.length+8)) (frame x) :=
  fun i k w => (((separate_pair i k w x y).seq (saved _ _ _ x)).seq
    (erased _ _ _ y)).seq (loaded _ _ _ x)

theorem second_cost (x y : Bits) :
    second.Carries (frame (pair x y)) (10*x.length+8+(3*x.length+3)) (frame y) :=
  fun i k w => (separate_pair i k w x y).seq (erased _ _ _ x)

end Uxn.ZK.Proof.Compiler.Routine

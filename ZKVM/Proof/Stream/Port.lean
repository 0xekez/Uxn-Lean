import ZKVM.Proof.Stream.Join

/-!
A pass may change the oracle between records. For pure passes the
same code also runs under any stack placement, over a nonempty key
suffix. An oracle call uses the physical key stack, initially empty.
-/
namespace Uxn.ZK.Proof.Stream
open Compiler

structure Port where
  place : Placement
  mode : Cost.Access
  key : Bits

def Port.oracle (m : Cost.Access) : Port := ⟨Equiv.refl _,m,[]⟩

variable {A B : Type}

def Moves (v : Port) (p : Routine A) (x w : Bits) (g : Oracle) (n : Nat)
    (a : A) (y u : Bits) (h : Oracle) :=
  ∀ r, (p v.place).Runs v.mode
    ⟨(Store.mk x v.key w).place v.place,r,g⟩ n a
    ⟨(Store.mk y v.key u).place v.place,advance n r,h⟩

def Sends (v : Port) (p : Routine Unit) (x : Bits) (g : Oracle) (n : Nat)
    (y : Bits) (h : Oracle) :=
  ∀ i w, Moves v p (frame x ++ i) w g n () (frame y ++ i) w h

namespace Moves
variable {v : Port} {p : Routine A} {q : Routine B} {a : A} {b : B}
  {x y z s t u : Bits} {g h k : Oracle} {n m : Nat}

theorem pure (v : Port) (g : Oracle)
    (act : p.Acts ⟨x,v.key,s⟩ n a ⟨y,v.key,t⟩) : Moves v p x s g n a y t g :=
  fun r => act v.place v.mode r g

theorem map (j : Moves v p x s g n a y t h) (f : A → B) :
    Moves v (p.map f) x s g n (f a) y t h := fun r => (j r).map _

theorem bind [Finite A] {next : A → Routine B} (j : Moves v p x s g n a y t h)
    (l : Moves v (next a) y t h m b z u k) :
    Moves v (p.bind next) x s g (n+m) b z u k := by
  intro r
  rw [advance_add]
  exact (j r).bind (l _)

theorem seq {p : Routine Unit} (j : Moves v p x s g n () y t h)
    (l : Moves v q y t h m b z u k) :
    Moves v (p.seq q) x s g (n+m) b z u k := j.bind (next := fun _ => q) l

variable [Finite A] {body : A → Routine (A ⊕ B)}

theorem stop (j : Moves v (body a) x s g n (.inr b) y t h) :
    Moves v (Routine.loop body a) x s g n b y t h :=
  fun r => Block.Runs.stop (body := fun a => body a v.place) (j r)

theorem again {a' : A} (j : Moves v (body a) x s g n (.inl a') y t h)
    (l : Moves v (Routine.loop body a') y t h m b z u k) :
    Moves v (Routine.loop body a) x s g (n+m) b z u k := by
  intro r
  rw [advance_add]
  exact Block.Runs.again (body := fun a => body a v.place) (j r) (l _)

end Moves

namespace Sends
variable {v : Port} {p q : Routine Unit} {x y z : Bits} {g h k : Oracle} {n m : Nat}

theorem pure (v : Port) (g : Oracle) (act : p.Carries (frame x) n (frame y)) :
    Sends v p x g n y g := fun i w => Moves.pure v g (act i v.key w)

theorem carries (act : ∀ v g, Sends v p x g n y g) : p.Carries (frame x) n (frame y) :=
  fun i k w π m r g => act ⟨π,m,k⟩ g i w r

theorem seq (a : Sends v p x g n y h) (b : Sends v q y h m z k) :
    Sends v (p.seq q) x g (n+m) z k := fun i w => (a i w).seq (b i w)

end Sends
end Uxn.ZK.Proof.Stream

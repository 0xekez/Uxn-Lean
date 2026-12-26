import ZKVM.Proof.Proximity.Bits
import ZKVM.Proof.Proximity.Fold

/-!
An additive evaluation domain is an injective linear image of a
binary cube. If a is the image of the first unit vector, then
Q(t) = t(t+a) collapses exactly the pairs differing in that bit.
The induced map on the remaining bits is again additive and injective.
-/
namespace Uxn.ZK.Proof.Proximity

structure Cube (f : Binary) (m : Nat) where
  point : VectorBits m → f.K
  inj : Function.Injective point
  add : ∀ x y, point (xorBits x y) = point x + point y

namespace Cube
variable {f : Binary} {m : Nat}

def extend (n : Nat) (x : VectorBits m) : VectorBits n :=
  fun i => if h : i.val < m then x ⟨i.val,h⟩ else false

def initial (le : m ≤ f.width) : Cube f m where
  point x := f.encode (extend f.width x)
  inj := by
    intro x y eq
    funext i
    have matchBit := congrFun (f.encode.injective eq) (i.castLE le)
    simpa [extend,i.isLt] using matchBit
  add x y := by
    rw [← f.additive]
    apply congrArg f.encode
    funext i
    by_cases h : i.val < m <;> simp [extend,xorBits,h]

def project (a x : f.K) := x*(x+a)

theorem project_add (a x y : f.K) :
    project a (x+y) = project a x + project a y := by
  calc
    _ = project a x + project a y + (x*y+x*y) := by unfold project; ring
    _ = _ := by rw [f.cancel,add_zero]

theorem project_eq {a x y : f.K} (same : project a x = project a y) :
    x = y ∨ x = y+a := by
  have zero : project a (x+y) = 0 := by rw [project_add,same,f.cancel]
  rcases mul_eq_zero.mp zero with eq|eq
  · exact .inl (add_right_cancel (eq.trans (f.cancel y).symm))
  · have eq' : x+y = a := add_right_cancel (eq.trans (f.cancel a).symm)
    exact .inr (add_right_cancel (eq'.trans (by rw [add_comm y a,add_assoc,f.cancel,add_zero])))

def push (b : Bool) (x : VectorBits m) : VectorBits (m+1) :=
  Fin.cons (α := fun _ => Bool) b x

theorem push_xor (b c : Bool) (x y : VectorBits m) :
    xorBits (push b x) (push c y) = push (xor b c) (xorBits x y) := by
  funext i
  cases i using Fin.cases <;> simp [xorBits,push]

variable (s : Cube f (m+1))

def delta := s.point (push true fun _ => false)

theorem other (x : VectorBits m) : s.point (push true x) = s.point (push false x) + s.delta := by
  unfold delta
  rw [← s.add,push_xor]
  rw [show xorBits x (fun _ => false) = x by funext i; simp [xorBits]]
  rfl

def drop : Cube f m where
  point := let a := s.delta
    fun x => project a (s.point (push false x))
  inj := by
    intro x y eq
    rcases project_eq eq with same|other
    · have := congrArg (Fin.tail (α := fun _ => Bool)) (s.inj same)
      simpa [push] using this
    · rw [← s.other] at other
      have := congrFun (s.inj other) 0
      simp [push] at this
  add x y := by
    rw [← project_add,← s.add,push_xor]
    rfl

end Cube
end Uxn.ZK.Proof.Proximity

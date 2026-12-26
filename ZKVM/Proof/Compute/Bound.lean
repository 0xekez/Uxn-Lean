import ZKVM.Proof.Stack.Growth

/-!
Polynomial bounds for a family of computations. The index keeps
the mathematical inputs and invariants. The machine can read only
the encoding that it receives.
-/
namespace Uxn.ZK.Proof.Compute

variable {I J : Type}

def Poly (s f : I → Nat) := ∃ d : Nat, ∀ i, f i ≤ (s i+2)^d

namespace Poly
variable {s f g : I → Nat}

theorem mono (p : Poly s f) (le : ∀ i, g i ≤ f i) : Poly s g := by
  obtain ⟨d,h⟩ := p
  exact ⟨d,fun i => (le i).trans (h i)⟩

theorem const (a : Nat) : Poly s (fun _ => a) :=
  ⟨a,fun _ => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (Nat.le_add_left ..) _)⟩

theorem base : Poly s s := ⟨1,fun i => by rw [Nat.pow_one]; omega⟩

theorem add (p : Poly s f) (q : Poly s g) : Poly s (fun i => f i + g i) := by
  obtain ⟨d,h⟩ := p
  obtain ⟨e,k⟩ := q
  refine ⟨max d e + 1,fun i => ?_⟩
  rw [Nat.pow_succ']
  refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.le_add_left 2 (s i)))
  rw [Nat.two_mul]
  exact Nat.add_le_add ((h i).trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
    ((k i).trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))

theorem mul (p : Poly s f) (q : Poly s g) : Poly s (fun i => f i * g i) := by
  obtain ⟨d,h⟩ := p
  obtain ⟨e,k⟩ := q
  exact ⟨d+e,fun i => by rw [Nat.pow_add]; exact Nat.mul_le_mul (h i) (k i)⟩

theorem pow (p : Poly s f) (d : Nat) : Poly s (fun i => f i ^ d) := by
  obtain ⟨e,h⟩ := p
  exact ⟨e*d,fun i => by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (h i) _⟩

theorem power (d : Nat) : Poly s (fun i => (s i+2)^d) := ⟨d,fun _ => le_rfl⟩

theorem sub (p : Poly s f) (g : I → Nat) : Poly s (fun i => f i - g i) :=
  p.mono fun _ => Nat.sub_le ..

theorem choose (p : Poly s f) (q : Poly s g) (b : I → Bool) :
    Poly s (fun i => if b i then f i else g i) :=
  (p.add q).mono (by intro i; split <;> omega)

theorem map (p : Poly s f) (a : J → I) :
    Poly (fun j => s (a j)) (fun j => f (a j)) := by
  obtain ⟨d,h⟩ := p
  exact ⟨d,fun j => h (a j)⟩

theorem comp {t : J → Nat} (p : Poly s f) (a : J → I) (q : Poly t (fun j => s (a j))) :
    Poly t (fun j => f (a j)) := by
  obtain ⟨d,h⟩ := p
  exact ((q.add (const 2)).pow d).mono (fun j => h (a j))

end Poly

structure Env (I : Type) where
  scale : I → Nat
  data : I → Bits
  small : Poly scale (fun i => (data i).length)

def Env.map (e : Env I) (a : J → I) : Env J where
  scale j := e.scale (a j)
  data j := e.data (a j)
  small := e.small.map a

end Uxn.ZK.Proof.Compute

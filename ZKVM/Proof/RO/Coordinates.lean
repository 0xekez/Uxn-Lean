import ZKVM.Proof.RO.Trials

/-! Multiply fair scores when any one bit query can affect only one
coordinate. The machine can switch coordinates after every answer. -/
namespace Uxn.ZK.Proof.RO

structure Coordinates where
  point : Nat → History → Nat
  fair : ∀ i, Fair (point i)
  separate : ∀ k, ∃ j : Nat, ∀ i, i ≠ j → ∀ t b, point i ((k,b)::t) = point i t

namespace Coordinates

def value (x : Coordinates) : Nat → History → Nat
  | 0, _ => 1
  | n+1, t => x.point n t * x.value n t

private theorem unchanged (x : Coordinates) (n : Nat) (t : History) (k : Bits) (b : Bool)
    (stable : ∀ i < n, x.point i ((k,b)::t) = x.point i t) :
    x.value n ((k,b)::t) = x.value n t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [value,value,stable n (by omega),ih (fun i h => stable i (by omega))]

theorem fair_value (x : Coordinates) (n : Nat) : Fair (x.value n) := by
  intro t k h
  obtain ⟨j,stable⟩ := x.separate k
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [value]
    by_cases eq : n = j
    · have prev (b : Bool) := x.unchanged n t k b fun i lt => stable i (by omega) t b
      rw [prev false,prev true,← Nat.add_mul,x.fair n t k h,Nat.mul_assoc]
    · rw [stable n eq t false,stable n eq t true,← Nat.mul_add,ih,Nat.mul_left_comm]

theorem fixed (x : Coordinates) (n : Nat) (t : History) (c : Nat)
    (all : ∀ i < n, x.point i t = c) : x.value n t = c^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [value,all n (by omega),ih (fun i hi => all i (by omega)),Nat.pow_succ']

end Coordinates
end Uxn.ZK.Proof.RO

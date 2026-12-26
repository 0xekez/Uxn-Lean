import ZKVM.Proof.Domain.Axes

/-! Evaluate cubes from their encoded axes in polynomial time. -/
namespace Uxn.ZK.Proof.Domain
open Arithmetic Proximity Compute

variable {I J : Type} {e : Env I} {d : Env J} {f : I → Binary} {m : I → Nat}

theorem Known.ofFn (w : Width e f) (count : Count e m)
    (v : (i : I) → Fin (m i) → (f i).K)
    (entry : ∀ {J : Type} {d : Env J} (a : J → I) (j : (u : J) → Fin (m (a u))),
      Access e d a → Count d (fun u => (j u).val) →
      Value d (fun u => f (a u)) (fun u => v (a u) (j u))) :
    Known e f (fun i => List.ofFn (v i)) := by
  refine make w (count.congr (fun _ => by simp)) ?_
  intro J d a j access idx
  let k (u : J) : Fin (m (a u)) := ⟨(j u).val,by simpa using (j u).isLt⟩
  exact (entry a k access idx).eq fun _ => by simp [k]

theorem Known.lookup {v : (i : I) → Fin (m i) → (f i).K}
    (h : Known e f (fun i => List.ofFn (v i))) (w : Width e f)
    (j : (i : I) → Fin (m i)) (idx : Count e (fun i => (j i).val)) :
    Value e f (fun i => v i (j i)) := by
  let k (i : I) : Fin (List.ofFn (v i)).length := ⟨(j i).val,by simp⟩
  exact (h.get w k idx).eq fun _ => by simp [k]

def Space (e : Env I) (f : I → Binary) {m : I → Nat}
    (s : (i : I) → Cube (f i) (m i)) :=
  Known e f (fun i => axes (s i))

namespace Space
variable {s : (i : I) → Cube (f i) (m i)}

theorem pull (v : Space e f s) {a : J → I} (g : Access e d a) :
    Space d (fun j => f (a j)) (fun j => s (a j)) := Known.pull v g

theorem dim (v : Space e f s) : Count e m :=
  (Known.count v).congr fun _ => by simp

theorem initial (w : Width e f) (n : Count e m) (le : ∀ i, m i ≤ (f i).width) :
    Space e f (fun i => Cube.initial (le i)) := by
  refine Known.ofFn w n (fun i j => (Cube.initial (le i)).point (axis j)) ?_
  intro J d a j access idx
  refine Value.bits (w.pull access) ?_
  intro K u b k more index
  refine ((idx.pull more).eq index).congr ?_
  intro r
  simp only [Cube.initial,Equiv.symm_apply_apply,Cube.extend,axis]
  split
  · rfl
  · next h =>
    have ne : (j (b r)).val ≠ (k r).val := by have := (j (b r)).isLt; omega
    simp [ne]

theorem point (v : Space e f s) (w : Width e f)
    {x : (i : I) → VectorBits (m i)} (input : Computes e (fun i => List.ofFn (x i))) :
    Value e f (fun i => (s i).point (x i)) := by
  refine Value.eq (x := fun i => ∑ j, if x i j then (s i).point (axis j) else 0)
    ?_ (fun i => (coordinates (s i) (x i)).symm)
  refine Value.sum w v.dim (fun i j => if x i j then (s i).point (axis j) else 0) ?_
  intro J d a j access idx
  have bit := Computes.lookup (v := fun u => x (a u)) (input.pull access) j idx
  have term := Known.lookup (v := fun u k => (s (a u)).point (axis k))
    (v.pull access) (w.pull access) j idx
  exact Value.select bit term (Value.zero (w.pull access))

end Space
end Uxn.ZK.Proof.Domain

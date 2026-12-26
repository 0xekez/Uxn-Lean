import ZKVM.Proof.Compute.Counter

/-!
Represent a vector by its successive bits, with its dimension
computed separately. Tabulation uses a single procedure for
all indices, including when the dimension depends on the input.
-/
namespace Uxn.ZK.Proof.Compute
variable {I : Type} {e : Env I} {n : I → Nat} {x : I → Bits}

theorem Computes.index (a : Computes e x) (b : Count e n) (le : ∀ i, n i < (x i).length) :
    Bit e (fun i => (x i)[n i]'(le i)) :=
  (a.atBit b).congr fun i => by simp [List.getElem?_eq_getElem (le i)]

theorem tabulate (size : Count e (fun i => (x i).length))
    (element : ∀ {J : Type} {d : Env J} (f : J → I) (t : J → Nat),
      Access e d f → Count d t → (lt : ∀ j, t j < (x (f j)).length) →
      Bit d (fun j => (x (f j))[t j]'(lt j))) : Computes e x := by
  suffices Computes e (fun i => (x i).take (x i).length) by simpa using this
  refine size.iterate (fun i j => (x i).take j) (Computes.const _ [])
    ⟨_,size.bound,fun _ _ le => (List.length_take_le ..).trans le⟩ ?_
  intro J d f t access idx lt prefixBits
  exact (prefixBits.append (element f t access idx lt)).congr fun j =>
    List.take_append_getElem (lt j)

theorem ofFn (a : Count e n) (v : (i : I) → Fin (n i) → Bool)
    (element : ∀ {J : Type} {d : Env J} (f : J → I) (t : (j : J) → Fin (n (f j))),
      Access e d f → Count d (fun j => (t j).val) → Bit d (fun j => v (f j) (t j))) :
    Computes e (fun i => List.ofFn (v i)) := by
  refine tabulate (by simpa using a) ?_
  intro J d f t access idx lt
  have ok (j : J) : t j < n (f j) := by simpa using lt j
  exact (element f (fun j => ⟨t j,ok j⟩) access idx).congr fun _ => by simp

theorem Computes.lookup {v : (i : I) → Fin (n i) → Bool}
    (a : Computes e (fun i => List.ofFn (v i))) (j : (i : I) → Fin (n i))
    (b : Count e (fun i => (j i).val)) : Bit e (fun i => v i (j i)) :=
  (a.index b (by simp)).congr fun _ => by simp

theorem Count.replicate {b : I → Bool} (a : Count e n) (flag : Bit e b) :
    Computes e (fun i => List.replicate (n i) (b i)) := by
  refine tabulate (by simpa using a) ?_
  intro J d f t access idx lt
  exact (Computes.pull (f := f) flag access).congr fun _ => by simp

end Uxn.ZK.Proof.Compute

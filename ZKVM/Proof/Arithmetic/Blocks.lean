import ZKVM.Proof.Compute.Vector

/-!
Polynomial-size tables of fixed-width blocks. Construction appends
one block per iteration. Selection skips a computed number of bits.
-/
namespace Uxn.ZK.Proof.Compute

def blocks {n : Nat} (f : Fin n → Bits) := (List.ofFn f).flatten

section
variable {n w : Nat} {f : Fin n → Bits}

private theorem partial_length (h : ∀ j, (f j).length = w) {i : Nat} (le : i ≤ n) :
    ((List.ofFn f).take i).flatten.length = i*w := by
  induction i with
  | zero => simp
  | succ i ih =>
    have lt : i < (List.ofFn f).length := by rw [List.length_ofFn]; omega
    rw [List.take_succ_eq_append_getElem lt,List.flatten_append,List.length_append,
      List.flatten_singleton,ih (by omega),List.getElem_ofFn,h,Nat.succ_mul]

private theorem take_all (f : Fin n → Bits) : (List.ofFn f).take n = List.ofFn f :=
  List.take_of_length_le (List.length_ofFn.le)

theorem blocks_length (h : ∀ j, (f j).length = w) : (blocks f).length = n*w := by
  simpa only [blocks,take_all] using partial_length h (le_refl n)

theorem block_at (h : ∀ j, (f j).length = w) (i : Fin n) :
    ((blocks f).drop (i.val*w)).take w = f i := by
  let x := List.ofFn f
  have lt : i.val < x.length := by simp [x]
  have split : x = x.take i.val ++ ([f i] ++ x.drop (i.val+1)) := by
    rw [← List.append_assoc,← show x[i.val] = f i by simp [x],
      List.take_append_getElem lt,List.take_append_drop]
  change (x.flatten.drop _).take _ = _
  rw [split,List.flatten_append,List.flatten_append,List.flatten_singleton,
    ← partial_length h i.isLt.le]
  change (((x.take i.val).flatten ++ _).drop (x.take i.val).flatten.length).take _ = _
  rw [List.drop_left,← h i,List.take_left]

end

variable {I : Type} {e : Env I} {n w : I → Nat} {f : (i : I) → Fin (n i) → Bits}

theorem Computes.block (a : Computes e (fun i => blocks (f i))) (width : Count e w)
    (size : ∀ i j, (f i j).length = w i) (j : (i : I) → Fin (n i))
    (index : Count e (fun i => (j i).val)) : Computes e (fun i => f i (j i)) :=
  ((a.drop (index.mul width)).take width).congr fun i => block_at (size i) (j i)

theorem build (count : Count e n) (width : Poly e.scale w) (size : ∀ i j, (f i j).length = w i)
    (element : ∀ {J : Type} {d : Env J} (g : J → I) (t : (j : J) → Fin (n (g j))),
      Access e d g → Count d (fun j => (t j).val) → Computes d (fun j => f (g j) (t j))) :
    Computes e (fun i => blocks (f i)) := by
  suffices Computes e (fun i => ((List.ofFn (f i)).take (n i)).flatten) by
    simpa only [blocks,take_all] using this
  refine count.iterate (fun i t => ((List.ofFn (f i)).take t).flatten) (Computes.const e [])
    ⟨_,count.bound.mul width,fun i t le => ?_⟩ ?_
  · rw [partial_length (size i) le]
    exact Nat.mul_le_mul_right _ le
  intro J d g t access idx lt acc
  refine (acc.append (element g (fun j => ⟨t j,lt j⟩) access idx)).congr fun j => ?_
  have ok : t j < (List.ofFn (f (g j))).length := by simpa using lt j
  rw [List.take_succ_eq_append_getElem ok,List.flatten_append,List.flatten_singleton,
    List.getElem_ofFn]

end Uxn.ZK.Proof.Compute

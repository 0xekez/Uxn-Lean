import ZKVM.Proof.Universal.Relations

/-!
A product binds the multiset of memory packets, including repetitions.
The independent composition challenge binds every residual on every row.
Both exceptional sets are fixed by the corresponding earlier commitments.
No polynomial needs to be constructed at run time.
-/
namespace Uxn.ZK.Proof.Universal

variable {K : Type} [Field K]

theorem product_perm (z : K) {xs ys : List K} (h : xs.Perm ys) :
    product z xs = product z ys :=
  (h.map (fun x => z - x)).prod_eq

/-- Running products after each input, excluding the initial 1. -/
def scan (z : K) (xs : List K) : List K :=
  (xs.scanl (fun p x => p * (z - x)) 1).tail

private theorem scan_complete (z : K) (xs : List K) (p : K) :
    Accumulates z xs (xs.scanl (fun a x => a * (z - x)) p).tail p (p * product z xs) := by
  induction xs generalizing p with
  | nil => simp [Accumulates, product]
  | cons x xs ih =>
    have next := ih (p * (z - x))
    rw [List.scanl_cons, List.tail_cons, show product z (x :: xs) = (z - x) * product z xs from rfl,
      ← mul_assoc]
    cases xs <;> simp only [List.scanl_nil, List.scanl_cons, List.tail_cons, Accumulates] at next ⊢
    all_goals exact ⟨trivial, next⟩

theorem Accumulates.result {z p last : K} {xs rs : List K}
    (h : Accumulates z xs rs p last) : p * product z xs = last := by
  induction xs generalizing rs p with
  | nil =>
    cases rs
    · simpa [product] using (show last = p from h).symm
    · exact False.elim h
  | cons x xs ih =>
    cases rs with
    | nil => exact False.elim h
    | cons r rs =>
      rw [Accumulates] at h
      rw [show product z (x :: xs) = (z - x) * product z xs from rfl, ← mul_assoc, ← h.1]
      exact ih h.2

theorem scan_law (K : Type) [Field K] : ScanLaw (K := K) scan := by
  constructor
  · intro z xs
    exact ⟨by simp [scan],by simpa only [scan,one_mul] using scan_complete z xs 1⟩
  · intro z xs rs last h
    simpa only [one_mul] using h.result

/-- Horner's rule traverses the residual columns in descending order. -/
def foldFast (z : K) (xs : List K) : K :=
  xs.reverse.foldl (fun a x => x + z * a) 0

@[csimp] theorem fold_eq : @fold = @foldFast := by
  funext K inst z xs
  simp only [foldFast, List.foldl_reverse]
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [fold, ih]; rfl

theorem fold_zero (z : K) {xs : List K} (vanish : ∀ x ∈ xs, x = 0) :
    fold z xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at vanish
    simp [fold, vanish.1, ih vanish.2]

theorem composition_zero {I : Type} (z : K) {columns : List (I → K)}
    (vanish : ∀ f ∈ columns, ∀ i, f i = 0) (i : I) :
    fold z (columns.map (· i)) = 0 := by
  apply fold_zero
  intro x hx
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hx
  exact vanish f hf i

noncomputable section
open Polynomial

private def packets (xs : List K) : K[X] :=
  ((xs : Multiset K).map (fun x => X - C x)).prod

private theorem packets_eval (xs : List K) (z : K) : (packets xs).eval z = product z xs := by
  simp [packets, product, eval_list_prod, Function.comp_def]

private theorem packets_degree (xs : List K) : (packets xs).natDegree = xs.length := by
  rw [packets, natDegree_multiset_prod_X_sub_C_eq_card, Multiset.coe_card]

theorem product_law (K : Type) [Field K] : ProductLaw K := by
  classical
  intro xs ys different
  have nz : packets xs - packets ys ≠ 0 := by
    intro zero
    have same := congrArg roots (sub_eq_zero.mp zero)
    rw [packets,packets,roots_multiset_prod_X_sub_C,roots_multiset_prod_X_sub_C] at same
    exact different (Multiset.coe_eq_coe.mp same)
  refine ⟨(packets xs - packets ys).roots.toFinset,
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_), ?_⟩
  · simpa only [packets_degree] using natDegree_sub_le (packets xs) (packets ys)
  · intro z eq
    rw [Multiset.mem_toFinset,mem_roots nz]
    change (packets xs - packets ys).eval z = 0
    rw [eval_sub, packets_eval, packets_eval, eq, sub_self]

private def residual : List K → K[X]
  | [] => 0
  | x :: xs => C x + X * residual xs

private theorem residual_eval (xs : List K) (z : K) :
    (residual xs).eval z = fold z xs := by
  induction xs <;> simp_all [residual,fold]

private theorem residual_zero {xs : List K} (zero : residual xs = 0) :
    ∀ x ∈ xs, x = 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [residual] at zero
    have hx : x = 0 := by simpa using congrArg (eval 0) zero
    rw [hx,map_zero,zero_add] at zero
    exact List.forall_mem_cons.mpr ⟨hx, ih ((mul_eq_zero.mp zero).resolve_left X_ne_zero)⟩

private theorem residual_degree (x : K) (xs : List K) :
    (residual (x :: xs)).natDegree ≤ xs.length := by
  induction xs generalizing x with
  | nil => simp [residual]
  | cons y ys ih =>
    rw [residual,List.length_cons]
    refine (natDegree_add_le ..).trans (max_le (by simp) ?_)
    exact (natDegree_mul_le ..).trans (by rw [natDegree_X,Nat.add_comm]; exact Nat.succ_le_succ (ih y))

theorem composition_law (K : Type) [Field K] : CompositionLaw K := by
  classical
  rintro I columns ⟨f,hf,i,nonzero⟩
  have nz : residual (columns.map (· i)) ≠ 0 :=
    fun h => nonzero (residual_zero h _ (List.mem_map_of_mem hf))
  refine ⟨(residual (columns.map (· i))).roots.toFinset,
    lt_of_le_of_lt ((Multiset.toFinset_card_le _).trans (card_roots' _)) ?_, ?_⟩
  · cases columns with
    | nil => contradiction
    | cons x xs =>
      rw [List.map_cons,List.length_cons]
      exact Nat.lt_succ_of_le ((residual_degree ..).trans_eq (List.length_map ..))
  · intro z h
    rw [Multiset.mem_toFinset,mem_roots nz]
    exact (residual_eval _ z).trans (h i)

end
end Uxn.ZK.Proof.Universal

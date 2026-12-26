import ZKVM.Proof.Universal.Bus

/-! The address-ordered witness is a permutation of the actual bus events.
Strictly increasing clocks within each address fix that address's entire
history. This argument applies to any purported permutation, independently
of the prover's choice of sorting algorithm. -/
namespace Uxn.ZK.Proof.Universal

theorem Loc.code_injective : Function.Injective Loc.code := by
  intro a b
  cases a <;> cases b <;> simp [Loc.code] <;> first | exact BitVec.eq_of_toNat_eq | omega

private def le (p q : Entry) : Bool :=
  decide (p.1.addr.code < q.1.addr.code ∨
    (p.1.addr.code = q.1.addr.code ∧ p.2 ≤ q.2))

def sort (xs : List Access) : List Entry := xs.zipIdx.mergeSort le

theorem sort_perm (xs : List Access) : (sort xs).Perm xs.zipIdx :=
  List.mergeSort_perm _ _

private def Before (p q : Entry) := p.2 < q.2

private theorem chronological (xs : List Access) (start : Nat) :
    (xs.zipIdx start).Pairwise Before := by
  induction xs generalizing start with
  | nil => exact .nil
  | cons x xs ih =>
    rw [List.zipIdx_cons, List.pairwise_cons]
    exact ⟨fun _ mem => List.le_snd_of_mem_zipIdx mem, ih _⟩

theorem sort_ordered (xs : List Access) : (sort xs).Pairwise Earlier := by
  have weak : (sort xs).Pairwise fun p q => le p q = true :=
    List.pairwise_mergeSort (le := le)
      (by simp only [le, decide_eq_true_eq]; intros; omega)
      (by simp only [le, Bool.or_eq_true, decide_eq_true_eq]; intros; omega) _
  have different : (sort xs).Pairwise fun p q => p.2 ≠ q.2 :=
    ((chronological xs 0).imp (fun h => Nat.ne_of_lt h)).perm
      (sort_perm xs).symm (fun h => Ne.symm h)
  apply (weak.and different).imp
  rintro p q ⟨lt,ne⟩
  rw [le, decide_eq_true_eq] at lt
  exact lt.imp_right fun ⟨same,prior⟩ =>
    ⟨Loc.code_injective same,Nat.lt_of_le_of_ne prior ne⟩

private theorem Earlier.trans {p q r : Entry} (pq : Earlier p q) (qr : Earlier q r) :
    Earlier p r := by
  rcases pq with lt|⟨eq,lt⟩ <;> rcases qr with next|⟨same,next⟩
  · exact .inl (Nat.lt_trans lt next)
  · exact .inl (same ▸ lt)
  · exact .inl (eq.symm ▸ next)
  · exact .inr ⟨eq.trans same,Nat.lt_trans lt next⟩

private theorem first {m : Store} {p : Entry} {ys : List Entry}
    (c : Chain m (some p) ys) : ∀ q ∈ ys, Earlier p q := by
  induction ys generalizing p with
  | nil => simp
  | cons y ys ih =>
    rw [Chain, Follows] at c
    simp only [List.forall_mem_cons]
    exact ⟨c.1.1,fun q mem => c.1.1.trans (ih c.2 q mem)⟩

theorem Chain.ordered {m : Store} {prev : Option Entry} {ys : List Entry}
    (c : Chain m prev ys) : ys.Pairwise Earlier := by
  induction ys generalizing prev with
  | nil => exact .nil
  | cons y ys ih =>
    rw [Chain] at c
    exact List.pairwise_cons.mpr ⟨first c.2,ih c.2⟩

/-- Once an address has been left, its value in the initial store no
longer affects any of the remaining local constraints. -/
private theorem past {p q : Entry} (lt : Earlier p q) (m : Store) (ys : List Entry) :
    Chain m (some q) ys ↔ Chain (p.1.apply m) (some q) ys := by
  induction ys generalizing q with
  | nil => rfl
  | cons y ys ih =>
    simp only [Chain, Follows, and_assoc]
    apply and_congr_right
    intro prior
    rw [← ih (lt.trans prior)]
    by_cases eq : q.1.addr = y.1.addr
    · simp only [eq, if_true]
    have ne : y.1.addr ≠ p.1.addr := by
      intro same
      have := congrArg Loc.code same
      rcases lt with before|⟨e,_⟩ <;> rcases prior with after|⟨e',_⟩
      · omega
      · exact eq e'
      · rw [e] at this; omega
      · exact eq e'
    rw [Access.apply,Function.update_of_ne ne]

theorem chain_iff_consistent (m : Store) {ys : List Entry} (ord : ys.Pairwise Earlier) :
    Chain m none ys ↔ Consistent m (ys.map Prod.fst) := by
  induction ys generalizing m with
  | nil => simp [Chain, Consistent]
  | cons p ys ih =>
    rw [List.map_cons, Consistent, ← ih _ ord.tail, Chain, Follows]
    apply and_congr_right
    intro _
    cases ys with
    | nil => rfl
    | cons q qs =>
      have pq := List.rel_of_pairwise_cons ord List.mem_cons_self
      simp only [Chain, Follows, pq, true_and]
      rw [past pq]
      simp [Access.apply, Function.update_apply, eq_comm]

private def atLoc (a : Loc) (q : Entry) := decide (q.1.addr = a)

private def History : Byte → List Entry → Prop
  | _, [] => True
  | v, q :: qs => v = q.1.old ∧ History q.1.new qs

/-- Byte consistency decomposes into independent single-address histories. -/
private theorem histories (m : Store) (ys : List Entry) :
    Consistent m (ys.map Prod.fst) ↔
      ∀ a, History (m a) (ys.filter (atLoc a)) := by
  induction ys generalizing m with
  | nil => simp [Consistent, History]
  | cons p ys ih =>
    simp only [List.map_cons, Consistent, ih, List.filter_cons, atLoc, decide_eq_true_eq]
    constructor
    · rintro ⟨old,tail⟩ a
      by_cases eq : p.1.addr = a
      · subst a
        rw [if_pos rfl,History]
        exact ⟨old,by simpa [Access.apply] using tail p.1.addr⟩
      · rw [if_neg eq]
        simpa [Access.apply,Function.update_of_ne (Ne.symm eq)] using tail a
    · intro h
      have head := h p.1.addr
      rw [if_pos rfl,History] at head
      refine ⟨head.1,fun a => ?_⟩
      by_cases eq : p.1.addr = a
      · subst a
        simpa [Access.apply] using head.2
      · simpa [Access.apply,eq,Function.update_of_ne (Ne.symm eq)] using h a

private theorem preserve {xs : List Access} {ys : List Entry} (perm : ys.Perm xs.zipIdx)
    (ord : ys.Pairwise Earlier) (a : Loc) :
    ys.filter (atLoc a) = xs.zipIdx.filter (atLoc a) := by
  have times : (ys.filter (atLoc a)).Pairwise Before := by
    apply List.pairwise_filter.mpr
    apply ord.imp
    intro p q prior pa qa
    simp only [atLoc,decide_eq_true_eq] at pa qa
    rcases prior with lt|⟨_,lt⟩
    · rw [pa,qa] at lt
      exact (Nat.lt_irrefl _ lt).elim
    · exact lt
  exact (perm.filter _).eq_of_pairwise
    (fun _ _ _ _ x y => (Nat.lt_asymm x y).elim) times ((chronological xs 0).filter _)

theorem memory_iff (m : Store) {xs : List Access} {ys : List Entry}
    (perm : ys.Perm xs.zipIdx) (ord : ys.Pairwise Earlier) :
    Chain m none ys ↔ Consistent m xs := by
  have same : Consistent m (ys.map Prod.fst) ↔ Consistent m (xs.zipIdx.map Prod.fst) := by
    rw [histories, histories]
    simp only [preserve perm ord]
  rw [chain_iff_consistent _ ord,same,List.zipIdx_map_fst]

theorem sort_correct : MemoryLaw sort :=
  ⟨sort_perm,fun m xs => (memory_iff m (sort_perm xs) (sort_ordered xs)).mpr,
    fun m _ _ perm chain => (memory_iff m perm chain.ordered).mp chain⟩

end Uxn.ZK.Proof.Universal

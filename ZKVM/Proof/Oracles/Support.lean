import ZKVM.Proof.Oracles.Basic

/-!
A read-only observation is possible in the reference model precisely
when repeated keys have consistent answers along every finite read path.
This is a support statement. It imposes no frequencies on first answers.
-/
namespace Uxn.ZK.Proof.Oracles

def afterReads (o : Service) (s : o.State) : List Bits → o.State
  | [] => s
  | k::ks => afterReads o (o.answer k none s).2 ks

/-- No key can change its reply after any finite sequence of other reads.
The path may itself contain the key, and the initial state is arbitrary. -/
def Consistent (o : Service) : Prop :=
  ∀ (s : o.State) (k : Bits) (ks : List Bits),
    (o.answer k none (afterReads o (o.answer k none s).2 ks)).1 =
      (o.answer k none s).1

variable {o : Service}

/-- A partial map is sufficient. Known answers are correct, each read
records its answer, and subsequent reads preserve all known bindings. -/
theorem consistent_of_persistent (known : o.State → Bits → Option Bool)
    (correct : ∀ s k b, known s k = some b → (o.answer k none s).1 = b)
    (record : ∀ s k, known (o.answer k none s).2 k = some (o.answer k none s).1)
    (keep : ∀ s k b j, known s k = some b → known (o.answer j none s).2 k = some b) :
    Consistent o := by
  have stable (s : o.State) (k : Bits) (b : Bool) (ks : List Bits)
      (hit : known s k = some b) : known (afterReads o s ks) k = some b := by
    induction ks generalizing s with
    | nil => exact hit
    | cons j js ih => exact ih _ (keep s k b j hit)
  intro s k ks
  exact correct _ _ _ (stable _ k _ ks (record s k))

theorem reference_consistent : Consistent reference := by
  apply consistent_of_persistent (o := reference) (fun s k => s.table.lookup k)
  · intro s k b hit
    change ((s : Oracle).answer k none).1 = b
    simp [Oracle.answer,hit]
  · intro s k
    change ((s : Oracle).answer k none).2.table.lookup k = some (s.answer k none).1
    cases h : (s : Oracle).table.lookup k <;> simp [Oracle.answer,h]
  · intro s k b j hit
    change ((s : Oracle).answer j none).2.table.lookup k = some b
    cases h : (s : Oracle).table.lookup j with
    | some => simpa [Oracle.answer,h] using hit
    | none =>
      have ne : k ≠ j := by rintro rfl; rw [hit] at h; contradiction
      simp [Oracle.answer,h,List.lookup_cons,beq_eq_false_iff_ne.mpr ne,hit]

private def skip (t : Tree Bool) : List Bits → Tree Bool
  | [] => t
  | k::ks => .ask k none (fun _ => skip t ks)

private theorem skip_readOnly (t : Tree Bool) (ok : t.ReadOnly) (ks : List Bits) :
    (skip t ks).ReadOnly := by
  induction ks with
  | nil => exact ok
  | cons k ks ih => exact .ask k (fun _ => ih)

private theorem skip_run (t : Tree Bool) (o : Service) (s : o.State) (ks : List Bits) :
    (skip t ks).run o s = t.run o (afterReads o s ks) := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih => exact ih _

/-- A one-bit observation suffices to test equality across any fixed gap. -/
def repeatTest (k : Bits) (ks : List Bits) : Tree Bool :=
  .ask k none fun b => skip (.ask k none (fun c => .done (c == b))) ks

theorem repeatTest_readOnly (k : Bits) (ks : List Bits) : (repeatTest k ks).ReadOnly :=
  .ask k fun _ => skip_readOnly _ (.ask k fun _ => .done _) ks

private theorem repeatTest_run (o : Service) (s : o.State) (k : Bits) (ks : List Bits) :
    ((repeatTest k ks).run o s).1 =
      ((o.answer k none (afterReads o (o.answer k none s).2 ks)).1 ==
        (o.answer k none s).1) := by
  simp only [repeatTest,Tree.run,skip_run]

theorem Supported.consistent (h : Supported o) : Consistent o := by
  intro s k ks
  obtain ⟨g,eq⟩ := h _ (repeatTest_readOnly k ks) s
  erw [repeatTest_run,repeatTest_run,reference_consistent g k ks,beq_self_eq_true] at eq
  exact beq_iff_eq.mp eq

private def Stable (o : Service) (s : o.State) (seen : List (Bits × Bool)) :=
  ∀ k b, seen.lookup k = some b → ∀ ks, (o.answer k none (afterReads o s ks)).1 = b

/-- Follow the same branch as `run`, prepending a binding only on its first
visit. Starting from the empty list gives the keys in reverse order of
first use, together with their original replies. -/
def Tree.record (o : Service) {α : Type} : Tree α → o.State →
    List (Bits × Bool) → List (Bits × Bool)
  | .done _, _, seen => seen
  | .ask k p next, s, seen =>
    let z := o.answer k p s
    let more := if (seen.lookup k).isSome then seen else (k,z.1)::seen
    record o (next z.1) z.2 more

/-- Preloading the final record makes every read a hit. Any initial
bindings stable under further reads are preserved in that record. -/
private theorem preload {α : Type} (h : Consistent o) (t : Tree α) (ro : t.ReadOnly)
    (s : o.State) (seen : List (Bits × Bool)) (ok : Stable o s seen) (r : Coins) :
    let g : Oracle := ⟨r,t.record o s seen⟩
    (∀ k b, seen.lookup k = some b → g.table.lookup k = some b) ∧
      t.run reference g = ((t.run o s).1,g) := by
  induction ro generalizing s seen with
  | done x => exact ⟨fun _ _ hit => hit,rfl⟩
  | @ask k branch _ ih =>
    let z := o.answer k none s
    let more := if (seen.lookup k).isSome then seen else (k,z.1)::seen
    have next : Stable o z.2 more ∧ more.lookup k = some z.1 ∧
        ∀ j b, seen.lookup j = some b → more.lookup j = some b := by
      cases e : seen.lookup k with
      | some b =>
        have eq : z.1 = b := ok k b e []
        rw [show more = seen by simp [more,e]]
        exact ⟨fun j c hit ks => ok j c hit (k::ks), eq.symm ▸ e, fun _ _ hit => hit⟩
      | none =>
        rw [show more = (k,z.1)::seen by simp [more,e]]
        refine ⟨?_,by simp,?_⟩
        · intro j b hit ks
          by_cases eq : j = k
          · subst j
            have same : z.1 = b := by simpa using hit
            exact (h s k ks).trans same
          · have old : seen.lookup j = some b := by
              simpa [List.lookup_cons,beq_eq_false_iff_ne.mpr eq] using hit
            exact ok j b old (k::ks)
        · intro j b hit
          have ne : j ≠ k := by rintro rfl; rw [e] at hit; contradiction
          simpa [List.lookup_cons,beq_eq_false_iff_ne.mpr ne] using hit
    obtain ⟨all,run⟩ := ih z.1 z.2 more next.1
    refine ⟨fun j b old => all j b (next.2.2 j b old),?_⟩
    let g : Oracle := ⟨r,(Tree.ask k none branch).record o s seen⟩
    have hit : g.table.lookup k = some z.1 := all _ _ next.2.1
    have read : reference.answer k none g = (z.1,g) := by
      change g.answer k none = _
      simp [Oracle.answer,hit]
    erw [Tree.run,read,Tree.run]
    exact run

/-- The reference table can reproduce the entire observed return value,
including the transcript when the client returns it. -/
theorem Consistent.realize {α : Type} (h : Consistent o) (t : Tree α) (ro : t.ReadOnly)
    (s : o.State) : ∃ g : Oracle, t.run reference g = ((t.run o s).1,g) := by
  exact ⟨_,(preload h t ro s [] (by simp [Stable]) (fun _ => false)).2⟩

theorem Consistent.supported (h : Consistent o) : Supported o := by
  intro t ro s
  obtain ⟨g,eq⟩ := h.realize t ro s
  exact ⟨g,(congrArg Prod.fst eq).symm⟩

theorem supported_of_persistent (known : o.State → Bits → Option Bool)
    (correct : ∀ s k b, known s k = some b → (o.answer k none s).1 = b)
    (record : ∀ s k, known (o.answer k none s).2 k = some (o.answer k none s).1)
    (keep : ∀ s k b j, known s k = some b → known (o.answer j none s).2 k = some b) :
    Supported o :=
  (consistent_of_persistent known correct record keep).supported

/-- The service can keep arbitrary bookkeeping as long as the read-only
view of the state stays fixed and determines every answer. -/
theorem supported_of_view {α : Type} (view : o.State → α) (f : α → Bits → Bool)
    (read : ∀ s k, (o.answer k none s).1 = f (view s) k)
    (fixed : ∀ s k, view (o.answer k none s).2 = view s) : Supported o := by
  apply supported_of_persistent (o := o) (fun s k => some (f (view s) k))
  · intro s k b hit
    exact (read s k).trans (Option.some.inj hit)
  · intro s k
    rw [fixed,read]
  · intro s k b j hit
    rw [fixed]
    exact hit

theorem supported_of_fixed (f : o.State → Bits → Bool)
    (read : ∀ s k, o.answer k none s = (f s k,s)) : Supported o :=
  supported_of_view (o := o) id f (fun s k => congrArg Prod.fst (read s k))
    (fun s k => congrArg Prod.snd (read s k))

end Uxn.ZK.Proof.Oracles

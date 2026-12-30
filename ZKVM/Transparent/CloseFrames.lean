import ZKVM.Transparent.Soundness

/-! A change in lazy sampling order for the security proof. At the first
bit of any frame sample its full digest prefix. The client sees only
the requested bit. Every earlier frame is complete at every first cut. -/
namespace Uxn.ZK.Proof.Accounting
open RO Oracles

def Full (l : Nat) (t g : History) :=
  ∀ s ∈ frames t, ∀ i < l, ∃ b, t.lookup (key s i) = some b ∧ g.lookup (key s i) = some b

structure Closed (l : Nat) (g : History) : Prop where
  now : Full l g g
  before : ∀ s ∈ frames g, Full l (Replies.before s g) g

theorem Closed.empty (l : Nat) : Closed l [] :=
  ⟨fun _ h => by contradiction,fun _ h => by contradiction⟩

private structure Batch (s : Bits) (g t : Oracle) : Prop where
  extendsTable : Extends g t
  touched : t.table = g.table ∨ s ∈ frames t.table
  steps : ∀ u ∈ frames t.table, (u ∈ frames g.table ∧
    Replies.before u t.table = Replies.before u g.table) ∨
    (u = s ∧ Replies.before u t.table = g.table)

variable {s k : Bits} {g t u : Oracle} {l : Nat}

private theorem Batch.refl (s : Bits) (g : Oracle) : Batch s g g :=
  ⟨Extends.refl _,.inl rfl,fun _ h => .inl ⟨h,rfl⟩⟩

private theorem Batch.push (a : Batch s g t) (eq : frameOf k = s) :
    Batch s g (bit k t).2 := by
  refine ⟨a.extendsTable.trans ((bit_stable k t).1),?_,?_⟩
  · simp only [bit,Oracle.answer]
    cases hit : t.table.lookup k with
    | some => exact a.touched
    | none => exact .inr (List.mem_cons.mpr (.inl eq.symm))
  simp only [bit,Oracle.answer]
  cases hit : t.table.lookup k with
  | some b => exact a.steps
  | none =>
    intro u mem
    by_cases older : u ∈ frames t.table
    · rw [Replies.before,if_pos older]
      exact a.steps u older
    · have us : u = s := ((List.mem_cons.mp mem).resolve_right older).trans eq
      right
      refine ⟨us,?_⟩
      rw [Replies.before,if_neg older]
      /- Any earlier write in this batch would already have activated s. -/
      exact a.touched.resolve_right (us ▸ older)

private def fetch (s : Bits) : Nat → Oracles.Tree Unit
  | 0 => .done ()
  | i+1 => .ask (key s i) none fun _ => fetch s i

private theorem fetch_read (s : Bits) (l : Nat) : (fetch s l).ReadOnly := by
  induction l with
  | zero => exact .done _
  | succ l ih => exact .ask _ fun _ => ih

private theorem fetch_count (s : Bits) (l : Nat) : Reads l ((fetch s l).run reference) := by
  induction l with
  | zero => exact .result _ _
  | succ l ih =>
    exact Reads.query (next := fun _ => (fetch s l).run reference) (key s l) (fun _ => ih)

private theorem fetch_fixed (s : Bits) (l : Nat) (c : Coins) :
    (fetch s l).run indexed c = ((),c) := by
  induction l with
  | zero => rfl
  | succ l ih => exact ih

private theorem fetch_saved (a : Batch s g t) :
    let out := ((fetch s l).run reference t).2
    Batch s g out ∧ Extends t out ∧ ∀ i < l, ∃ b, out.table.lookup (key s i) = some b := by
  induction l generalizing t with
  | zero => exact ⟨a,Extends.refl _,by simp⟩
  | succ l ih =>
    have b := bit_stable (key s l) t
    obtain ⟨batch,ext,earlier⟩ := ih (a.push (frameOf_key s l))
    refine ⟨batch,b.1.trans ext,fun i hi => ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|lt
    · refine ⟨(bit (key s i) t).1,ext _ _ ?_⟩
      simp only [bit,Oracle.answer]
      cases e : t.table.lookup (key s i) <;> simp [e]
    · exact earlier i lt

private theorem finish (a : Batch s g t) (ok : Closed l g.table)
    (full : ∀ i < l, ∃ b, t.table.lookup (key s i) = some b) :
    Closed l t.table := by
  have move (v : History) (f : Full l v g.table) : Full l v t.table := by
    intro u b i lt
    obtain ⟨d,p,q⟩ := f u b i lt
    exact ⟨d,p,a.extendsTable _ _ q⟩
  constructor
  · intro u b i lt
    rcases a.steps u b with ⟨old,_⟩ | ⟨rfl,_⟩
    · obtain ⟨d,_,q⟩ := ok.now u old i lt
      exact ⟨d,a.extendsTable _ _ q,a.extendsTable _ _ q⟩
    · obtain ⟨d,q⟩ := full i lt
      exact ⟨d,q,q⟩
  · intro u b
    rcases a.steps u b with ⟨old,eq⟩ | ⟨_,eq⟩
    · rw [eq]; exact move _ (ok.before u old)
    · rw [eq]; exact move _ ok.now

private def widen (l : Nat) {α : Type} : Oracles.Tree α → Oracles.Tree α
  | .done x => .done x
  | .ask k p f => .ask k p fun b => (fetch (frameOf k) l).bind fun _ => widen l (f b)

private theorem fixed {α : Type} (t : Oracles.Tree α) (c : Coins) :
    (widen l t).run indexed c = t.run indexed c := by
  induction t generalizing c with
  | done => rfl
  | ask k p f ih =>
    simp only [widen,Oracles.Tree.run,Oracles.Tree.run_bind]
    change ((widen l (f (c (keyIndex k)))).run indexed ((fetch (frameOf k) l).run indexed c).2) = _
    rw [fetch_fixed]
    exact ih _ c

private theorem safe {α : Type} {t : Oracles.Tree α} (h : t.ReadOnly) :
    (widen l t).ReadOnly := by
  induction h with
  | done => exact .done _
  | ask k _ ih =>
    rw [widen]
    exact .ask k fun b => (fetch_read _ _).bind (fun _ => ih b)

/-- A proof-only client. It consumes at most l+1 reads per real call,
has the same output law and can reproduce the original computation from
its final table without consuming a single new bit. -/
theorem completeFrames (l : Nat) {q : Nat} {f : Read Bool} (h : Reads q f) :
    ∃ u : Read Bool, Reads ((l+1)*q) u ∧
      (∀ g, Closed l g.table → Closed l (u g).2.table ∧ f (u g).2 = u g) ∧
      ∃ k, ∀ m ≥ k, Game.wins m (fun r => (f {tape := r}).1) =
        Game.wins m (fun r => (u {tape := r}).1) := by
  have build : ∃ t : Oracles.Tree Bool, t.ReadOnly ∧ t.run reference = f ∧
      Reads ((l+1)*q) ((widen l t).run reference) ∧
      ∀ g : Oracle, Closed l g.table →
        let z := (widen l t).run reference g
        Closed l z.2.table ∧ f z.2 = z := by
    induction h with
    | result b q => exact ⟨.done b,.done _,rfl,.result _ _,fun g h => ⟨h,rfl⟩⟩
    | @query q k next _ ih =>
      choose t ro run count back using ih
      let w := fun b => (fetch (frameOf k) l).bind fun _ => widen l (t b)
      have eq (b : Bool) : (w b).run reference =
          (show Read Bool from (fetch (frameOf k) l).run reference >>= fun _ =>
            (widen l (t b)).run reference) :=
        funext fun g => Oracles.Tree.run_bind ..
      refine ⟨.ask k none t,.ask _ ro,?_,?_,?_⟩
      · funext g
        rw [Oracles.Tree.run,run]
        rfl
      · rw [Nat.mul_succ,show (l+1)*q + (l+1) = l + (l+1)*q + 1 by omega]
        refine Reads.query (next := fun b => (w b).run reference) k (fun b => ?_)
        rw [eq]
        exact (fetch_count _ _).bind fun _ => count b
      · intro g ok
        let a := bit k g
        let r := ((fetch (frameOf k) l).run reference a.2).2
        let z := (widen l (t a.1)).run reference r
        change Closed l ((w a.1).run reference a.2).2.table ∧
          (bit k >>= next) ((w a.1).run reference a.2).2 = (w a.1).run reference a.2
        rw [eq]
        obtain ⟨batch,ex,full⟩ := fetch_saved (l := l) ((Batch.refl (frameOf k) g).push rfl)
        obtain ⟨done,same⟩ := back a.1 r (finish batch ok full)
        refine ⟨done,?_⟩
        have growth : Extends r z.2 := ((count a.1).stable r).1
        have read : bit k z.2 = (a.1,z.2) := (bit_stable k g).2 _ (ex.trans growth)
        change next (bit k z.2).1 (bit k z.2).2 = z
        rw [read]
        exact same
  obtain ⟨t,ro,run,count,back⟩ := build
  obtain ⟨a,ha⟩ := indexed_readExact t ro
  obtain ⟨b,hb⟩ := indexed_readExact (widen l t) (safe ro)
  refine ⟨_,count,back,max a b,fun m hm => ?_⟩
  rw [← run]
  change Game.wins m (t.eval reference) = Game.wins m ((widen l t).eval reference)
  rw [← ha m (by omega),← hb m (by omega)]
  exact congrArg (Game.wins m) (funext fun c => congrArg Prod.fst (fixed t c).symm)

end Uxn.ZK.Proof.Accounting

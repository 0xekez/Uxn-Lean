import ZKVM.Proof.Oracles.Support

/-! Simulate programming with a private memo over read-only oracle access. -/
namespace Uxn.ZK.Proof.Oracles

def ReadExact (o : Service) : Prop :=
  ∀ t : Tree Bool, t.ReadOnly → ∃ m₀, ∀ m ≥ m₀,
    Game.wins m (t.eval o) = Game.wins m (t.eval reference)

variable {o : Service} {α : Type}

namespace Simulation

abbrev Memo := List (Bits × Bool)

def resolve (m : Memo) (k : Bits) (p : Option Bool) (raw : Bool) : Bool × Memo :=
  match m.lookup k with
  | some b => (b,m)
  | none =>
    let b := p.getD raw
    (b,(k,b)::m)

/-- A client which needs no programming interface. The visible branch is
chosen from the memo, the program request, or the answer to an ordinary read. -/
def translate : Tree α → Memo → Tree α
  | .done x, _ => .done x
  | .ask k p next, m =>
    .ask k none fun raw =>
      let z := resolve m k p raw
      translate (next z.1) z.2

theorem readOnly (t : Tree α) (m : Memo) : (translate t m).ReadOnly := by
  induction t generalizing m with
  | done x => exact .done x
  | ask k _ _ ih => exact .ask k (fun _ => ih _ _)

end Simulation

open Simulation

def overlay (o : Service) : Service where
  State := o.State × Memo
  start r := (o.start r,[])
  answer k p s :=
    let u := o.answer k none s.1
    let z := resolve s.2 k p u.1
    (z.1,u.2,z.2)

namespace Simulation

theorem run (o : Service) (t : Tree α) (s : o.State) (m : Memo) :
    (translate t m).run o s =
      let z := t.run (overlay o) (s,m)
      (z.1,z.2.1) := by
  induction t generalizing s m with
  | done => rfl
  | ask k p next ih =>
    simp only [translate,Tree.run]
    exact ih _ _ _

theorem eval (o : Service) (t : Tree α) :
    t.eval (overlay o) = (translate t []).eval o :=
  funext fun r => (congrArg Prod.fst (run o t (o.start r) [])).symm

private def SameKeys (m v : Memo) := ∀ k, m.lookup k = none ↔ v.lookup k = none

private theorem SameKeys.insert {m v : Memo} (same : SameKeys m v) (k : Bits) (b c : Bool) :
    SameKeys ((k,b)::m) ((k,c)::v) := by
  intro j
  by_cases e : j = k
  · subst j; simp
  · simpa [List.lookup_cons,beq_eq_false_iff_ne.mpr e] using same j

/-- At the reference service only the sets of previously asked keys
must agree. Values may differ because programmed replies are local.
Both computations retain the same suffix of the random tape. -/
private theorem reference_run (t : Tree α) (r : Coins) (m v : Memo) (same : SameKeys m v) :
    ((translate t v).run reference ⟨r,m⟩).1 = (t.run reference ⟨r,v⟩).1 := by
  induction t generalizing r m v with
  | done => rfl
  | ask k p next ih =>
    cases hit : m.lookup k with
    | none =>
      have miss := (same k).mp hit
      simp only [translate,Tree.run,reference,Oracle.answer,resolve,hit,miss,Option.getD_none]
      exact ih _ _ _ _ (same.insert _ _ _)
    | some b =>
      cases cached : v.lookup k with
      | none => rw [(same k).mpr cached] at hit; contradiction
      | some c =>
        simp only [translate,Tree.run,reference,Oracle.answer,resolve,hit,cached]
        exact ih c r _ _ same

theorem reference_eval (t : Tree α) : (translate t []).eval reference = t.eval reference :=
  funext fun r => reference_run t r [] [] (fun _ => Iff.rfl)

open private Stable from ZKVM.Proof.Oracles.Support

/-- Without programming the memo never changes an observed reply. Its
contents agree with the service after every possible sequence of reads. -/
private theorem faithful (law : Consistent o) (t : Tree α) (ro : t.ReadOnly)
    (s : o.State) (m : Memo) (ok : Stable o s m) :
    (translate t m).run o s = t.run o s := by
  induction ro generalizing s m with
  | done => rfl
  | ask k _ ih =>
    let z := o.answer k none s
    have old : Stable o z.2 m := fun j b hit ks => ok j b hit (k::ks)
    rw [translate,Tree.run,Tree.run]
    cases hit : m.lookup k with
    | some b =>
      have answer : (o.answer k none s).1 = b := ok k b hit []
      simp only [resolve,hit,answer]
      exact ih b _ _ old
    | none =>
      simp only [resolve,hit,Option.getD_none]
      apply ih
      intro j b found ks
      by_cases e : j = k
      · subst j
        have eq : z.1 = b := by simpa [z] using found
        exact (law s k ks).trans eq
      · exact old j b (by simpa [List.lookup_cons,beq_eq_false_iff_ne.mpr e] using found) ks

theorem read_run (law : Supported o) (t : Tree α) (ro : t.ReadOnly) (s : o.State) :
    let z := t.run (overlay o) (s,[])
    (z.1,z.2.1) = t.run o s :=
  (run o t s []).symm.trans (faithful law.consistent t ro s [] (by simp [Stable]))

end Simulation

theorem overlay_exact (law : ReadExact o) : Exact (overlay o) := by
  intro t
  obtain ⟨m₀,eq⟩ := law _ (readOnly t [])
  refine ⟨m₀,fun m h => ?_⟩
  rw [Simulation.eval,eq m h,reference_eval]

/-- A read-only program can run directly on the underlying service. -/
theorem overlay_read (law : Supported o) (t : Tree α) (ro : t.ReadOnly) (r : Coins) :
    t.eval (overlay o) r = t.eval o r :=
  congrArg Prod.fst (read_run law t ro (o.start r))

end Uxn.ZK.Proof.Oracles

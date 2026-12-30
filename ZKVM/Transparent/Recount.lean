import ZKVM.Transparent.Queries

/-! Substitute an extensionally equal query tree *after* the change of
sampling order. This avoids charging every stack instruction as a query.
Equality includes the remaining tape and the entire prior history. -/
namespace Uxn.ZK.Transparent
open Proof.Oracles
open Proof.Universal
open Proof.Realization (Aligned)
open Code (bits)
open private Family.deliver from ZKVM.Proof.Universal.Privacy.Distance
open private reference_bound from ZKVM.Transparent.Security

noncomputable section
namespace Queries

def budget (n : Nat) (x : PublicInput) (y : PublicOutput) :=
  count n (uxn.cap n x y) (Limits.depth n x) (uxn.width n x y) 14 (Limits.depth n x+1)

theorem real_count (n : Nat) (r : Run) (p : Coins) :
    Budgeted true (budget n r.input r.output) (original n r p) := by
  let i := uxn.family.task n r.input r.output
  let label := Proof.Protocol.statement (r.input,r.output)
  have h := actual i.circuit label (uxn.family.source n r)
    (Circuit.random n i.capacity i.height i.base i.aux i.slots p)
  have eq : original n r p = fun g => Proof.Privacy.message r.input r.output
      (i.circuit.prove label (uxn.family.source n r)
        (Circuit.random n i.capacity i.height i.base i.aux i.slots p) g) :=
    funext (Family.deliver uxn.family n r p)
  rw [eq]
  exact h.map (fun t => some (bits r.output ++ bits (Proof.Serial.encode label t)))

theorem sim_count (n : Nat) (r : Run) (p : Coins) :
    Budgeted false (budget n r.input r.output) (dummy n r p) := by
  let label := Proof.Protocol.statement (r.input,r.output)
  let i := uxn.family.task n r.input r.output
  have h := (simulated i.circuit label p).map
    (fun t => some (bits r.output ++ bits (Proof.Serial.encode label t)))
  have eq : dummy n r p = fun g =>
      (some (bits r.output ++ bits (Proof.Serial.encode label (i.circuit.simulate label p g).1)),
        (i.circuit.simulate label p g).2) := by
    funext g
    simp only [dummy,Proof.Universal.view,Processor.argument,Family.argument,Family.simulation,
      Option.map_some,label,i]
  rw [eq]
  exact h

variable {ro : Bool} {F G : Party} {n v B q : Nat} {P : Proof.Producer}

theorem transferred (align : Aligned (interpret F) P)
    (b : ∀ n r c, Budgeted ro (budget n r.input r.output) (P n r c))
    (n : Nat) (r : Run) (p : Coins) :
    Budgeted ro (budget n r.input r.output) (interpret F n r p) := by
  obtain ⟨k,t,_,eq⟩ := align n r
  let c : Coins := fun j => if h : j < k then p (t ⟨j,h⟩) else false
  rw [eq p c (by intro i; simp [c,i.isLt])]
  exact b ..

/-- Select the tree by its semantics, including the final oracle state.
Equivalent private tapes therefore select the same tree. -/
theorem recount (align : Aligned (interpret F) P)
    (b : ∀ n r c, Budgeted ro (budget n r.input r.output) (P n r c)) :
    ∃ G : Party, interpret G = interpret F ∧ (ro = true → Ordinary G) ∧
      ∀ n B v q a, Law F n B v a →
        (∀ r s, (bits ((r,s) : Run × ByteArray)).length ≤ B → budget n r.input r.output ≤ q) →
        Law G n B v q := by
  classical
  let tree (q : Nat) (f : Proof.RO.Read (Option Bits)) :=
    if h : Budgeted ro q f then h.choose else Tree.done none
  have sel {q : Nat} {f : Proof.RO.Read (Option Bits)} (h : Budgeted ro q f) :
      Calls q (tree q f) ∧ (ro = true → (tree q f).ReadOnly) ∧ (tree q f).run reference = f := by
    rw [show tree q f = h.choose by unfold tree; rw [dif_pos h]]
    exact h.choose_spec
  let G : Party := fun n r p => tree (budget n r.input r.output) (interpret F n r p)
  have ok (n r p) := sel (transferred align b n r p)
  refine ⟨G,funext fun n => funext fun r => funext fun p => (ok n r p).2.2,
    fun h n r p => (ok n r p).2.1 h,?_⟩
  intro n B v q a law limit r s small
  refine ⟨fun p => (ok n r p).1.weaken (limit r s small),?_⟩
  intro p t e
  unfold G interpret
  rw [(law r s small).2 p t e]

theorem replace_game (A : Cost.PPT) (same : interpret G = interpret F) :
    game reference A G = game reference A F := by
  have agree (n r p) : (G n r p).run reference = (F n r p).run reference :=
    congrFun (congrFun (congrFun same n) r) p
  have runs (n B : Nat) (c : Coins) (t : Nat) (x : Bits) (g : Proof.Oracle) :
      (play A B (G n) c t x).run reference g = (play A B (F n) c t x).run reference g := by
    induction t generalizing x g with
    | zero => rfl
    | succ t ih =>
      rw [play,play,Tree.run_bind,Tree.run_bind]
      cases request B _ with
      | stop => rfl
      | ask r s le =>
        simp only [respond,Tree.run_bind,agree]
        split
        · rfl
        · exact ih ..
  funext n c
  simp only [game,trial,Tree.eval,Tree.run_bind,runs]

end Queries

open Queries (recount budget replace_game)

def calls (A : Cost.PPT) (P : Protocol) (S : Proof.Simulator) (n : Nat) :=
  fuel n (bound A n) P.degree + fuel n (bound A n) S.degree

theorem privacy_bound :
    ∃ S : Simulator, ∀ (A : Cost.PPT) (n q l : Nat),
      (∀ r s, (bits ((r,s) : Run × ByteArray)).length ≤ bound A n →
        budget n r.input r.output ≤ q ∧ 2^(Limits.depth n r.input+4) ≤ l) →
      ∃ k, ∀ m ≥ k,
        Int.natAbs (Game.wins m (real maskedSystem A n) - Game.wins m (ideal S A n)) * 2^(3*n) ≤
          2^m * (bound A n * fee l (cost (bound A n) q (bound A n))) := by
  obtain ⟨P,S,eq,real,ideal⟩ := programs
  obtain ⟨R,rEq,ordinary,rc⟩ := recount real Queries.real_count
  obtain ⟨I,iEq,_,ic⟩ := recount ideal Queries.sim_count
  refine ⟨simulator S,?_⟩
  intro A n q l size
  let B := bound A n
  have cap (r s) (small : (bits ((r,s) : Run × ByteArray)).length ≤ B) :=
    (size r s small).1
  obtain ⟨v,k,hv,one⟩ := local_bound (R := R) (I := I)
    (rEq.symm ▸ real) (iEq.symm ▸ ideal) n B (cost B q B) (calls A P S n) l
    (fun r s small => (size r s small).2)
  have rl := rc n B v q _ (actual_law (Nat.le_add_right ..) hv) cap
  have il := ic n B v q _ (simulated_law (Nat.le_add_left ..) hv) cap
  obtain ⟨r,hr⟩ := counts A _ (actual_finite P) n
  obtain ⟨i,hi⟩ := counts A _ (simulated_finite S) n
  refine ⟨max (max r i) (2*(room B v + cost B q B + k)),fun m hm => ?_⟩
  rw [linked P eq,real_game,ideal_game,
    hr m (by omega),hi m (by omega),← replace_game A rEq,← replace_game A iEq]
  exact (reference_bound A rl il (ordinary rfl) one (by unfold B at hm; omega)
    (by unfold B at hm; omega)).abs

end
end Uxn.ZK.Transparent

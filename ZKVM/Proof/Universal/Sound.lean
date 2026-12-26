import ZKVM.Proof.Universal.Challenges
import ZKVM.Proof.Protocol.Dispatch

/-! From authenticated openings to the application claim. The only
application argument is the first-round binding theorem. All subsequent
losses have already been accounted for by the challenge rule. -/
namespace Uxn.ZK.Proof.Universal
open Proximity Geometry Protocol

namespace Circuit
variable {n c h k l s : Nat} (v : Circuit n c h k l s) {goal : Prop}

private theorem three {xs : Fri.Entries} (len : xs.length = 3) :
    ∃ b a p, xs = [p,a,b] := by
  match xs with
  | [p,a,b] => exact ⟨_,_,_,rfl⟩
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at len

theorem common_point {P : Point h → Prop}
    (small : (FriSupport.failures P).card ≤ FriSupport.quarter 0 (h+1)) : ∃ i, P i := by
  by_contra! no
  have all : FriSupport.failures P = Finset.univ := by ext; simp [FriSupport.failures,no]
  rw [all,Finset.card_univ,← FriSupport.four_quarters] at small
  have pos : 0 < FriSupport.quarter 0 (h+1) := by unfold FriSupport.quarter; positivity
  omega

theorem establish {base aux proof : Protocol.Entry} {u : Point h → Scalar c h}
    {P : Point h → Prop} (good : v.Safe goal [proof,aux,base])
    (code : u ∈ rs ((layers c h).points (h+1)) (degree 0 (h+1)))
    (small : (FriSupport.failures P).card ≤ FriSupport.quarter 0 (h+1))
    (pass : ∀ i, P i → v.plan.Holds [proof,aux,base] i (u i)) : goal := by
  obtain ⟨i,yes⟩ := common_point small
  obtain ⟨⟨hb,ha,hq⟩,_⟩ := (v.holds _ _ _ _ _).mp (pass i yes)
  have first : v.Implication goal (v.assignment k base.rows) ((FieldAt c h).read base.message.reply) :=
    good.1.1.2 hb
  have second := good.1.2 ha
  have third := good.2 hq
  have localChecks (i) (hit : P i) := ((v.holds _ _ _ _ _).mp (pass i hit)).2
  rw [← Geometry.code c v.slots] at code
  rw [← Geometry.radius] at small
  have eq := (v.gates ((FieldAt c h).read base.message.reply)).recover
    (z := (FieldAt c h).read aux.message.reply) third code small
    (fun i hit => (localChecks i hit).1) (fun i hit => (localChecks i hit).2)
  rw [v.original] at eq
  exact first (v.assignment l aux.rows) (second eq)

theorem sound (bind : v.Binding goal) {xs : Fri.Entries} {as : List Answer}
    (safe : (v.plan.rule (v.prior bind)).safe xs)
    (valid : ∀ a ∈ as, Answer.Valid xs a)
    (accepted : v.plan.test (xs.map Protocol.Entry.message) as = true) : goal := by
  cases xs with
  | nil => contradiction
  | cons e xs =>
    obtain ⟨layout,prior,code⟩ := v.plan.sound safe valid accepted
    obtain ⟨u,mem,P,small,pass⟩ := code
    have len := layout.1
    rw [List.length_map] at len
    obtain ⟨base,aux,proof,eq⟩ := three (xs := xs.drop (h+1)) (by rw [List.length_drop]; omega)
    have good : v.Safe goal (xs.drop (h+1)) := prior
    rw [eq] at good
    refine v.establish good mem small ?_
    intro i hit
    rw [← eq]
    exact (pass i hit).2

theorem rejects (bind : v.Binding goal) (no : ¬ goal) :
    Rejects (v.plan.rule (v.prior bind)) v.plan.test :=
  fun _ _ safe valid => Bool.eq_false_iff.mpr fun yes => no (v.sound bind safe valid yes)

end Circuit
end Uxn.ZK.Proof.Universal

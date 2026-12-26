import ZKVM.Proof.FixedMachine.Local

/-! A deterministic finite control can make internal moves between
successive input events. Only a terminating sequence defines a
transition. The observer below is used exclusively to witness the
machine bound. The concrete prover always emits each tick from the
ordinary sparse CPU trace. -/
namespace Uxn.ZK.Proof.Universal.Controller.Capture
open Uxn.ZK.Proof.Stream

structure Move (Q : Type) where
  next : Q
  take : Bool
  output : List Bits

section
variable {Q A : Type} (step : Q → A → Move Q) (a : A)

inductive Burst : Q → Q × List Bits → Prop
  | take (q : Q) : (step q a).take = true →
      Burst q ((step q a).next,(step q a).output)
  | again (q : Q) : (step q a).take = false →
      Burst (step q a).next (r,z) → Burst q (r,(step q a).output ++ z)

variable {step a}

theorem Burst.unique {q : Q} {v w : Q × List Bits}
    (x : Burst step a q v) (y : Burst step a q w) : v = w := by
  induction x generalizing w with
  | take q p =>
    cases y with
    | take => rfl
    | again _ h => simp [p] at h
  | again q p _ ih =>
    cases y with
    | take _ h => simp [p] at h
    | again _ _ b => cases ih b; rfl

noncomputable def advance (step : Q → A → Move Q) (q : Q) (a : A) : Q × List Bits := by
  classical
  exact if h : ∃ w, Burst step a q w then h.choose else (q,[])

theorem Burst.chosen {q : Q} {v : Q × List Bits} (p : Burst step a q v) :
    advance step q a = v := by
  have h : ∃ w, Burst step a q w := ⟨v,p⟩
  rw [advance,dif_pos h]
  exact h.choose_spec.unique p

structure Runs (step : Q → A → Move Q) (q : Q) (xs : List A) (out : List Bits) : Prop where
  ready : ∀ b bs, xs = b::bs → ∃ w, Burst step b q w
  result : (walk (advance step) q xs).2 = out

namespace Runs
variable {q : Q} {xs : List A} {out : List Bits}

theorem take (h : (step q a).take = true)
    (tail : Runs step (step q a).next xs out) :
    Runs step q (a::xs) ((step q a).output ++ out) := by
  have t := Burst.take (step := step) (a := a) q h
  constructor
  · rintro _ _ eq
    cases eq
    exact ⟨_,t⟩
  · rw [walk,t.chosen]
    exact congrArg ((step q a).output ++ ·) tail.result

theorem again (h : (step q a).take = false)
    (tail : Runs step (step q a).next (a::xs) out) :
    Runs step q (a::xs) ((step q a).output ++ out) := by
  obtain ⟨⟨r,z⟩,t⟩ := tail.ready _ _ rfl
  have p := Burst.again q h t
  constructor
  · rintro _ _ eq
    cases eq
    exact ⟨_,p⟩
  · rw [walk,p.chosen,←tail.result,walk,t.chosen]
    exact List.append_assoc ..

theorem idle (h : ∀ a, step q a = ⟨q,true,[]⟩) (xs : List A) : Runs step q xs [] := by
  induction xs with
  | nil => exact ⟨(fun _ _ e => by cases e),rfl⟩
  | cons a xs ih =>
    have eq := @take Q A step a q xs [] (by rw [h]) (by rw [h]; exact ih)
    rw [h] at eq
    exact eq

end Runs
end

end Uxn.ZK.Proof.Universal.Controller.Capture

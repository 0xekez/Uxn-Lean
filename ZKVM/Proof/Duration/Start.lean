import ZKVM.Proof.Duration.Remainder

/-! Public reset with the exact three failure cases from Global.start. -/
namespace Uxn.ZK.Proof.Sources
open Compute Compiler Uxn.ZK.Proof.Stream
open Uxn.ZK.Interpreter (residual Cursor)
open private unpack from ZKVM.Proof.Global.Start

theorem start_eq (x : PublicInput) (fit : x.rom.size ≤ 0xff00) :
    Global.start x =
      match residual (observed x fit).1 with
      | none => none
      | some s => if spent x fit ≤ x.steps then
          some ⟨s,x.steps-spent x fit,before x fit⟩ else none := by
  rw [Global.start,dif_pos fit]
  rfl

theorem start_ok (x : PublicInput) (fit : x.rom.size ≤ 0xff00) :
    (Global.start x).isSome =
      ((residual (observed x fit).1).isSome && decide (spent x fit ≤ x.steps)) := by
  rw [start_eq x fit]
  cases residual (observed x fit).1 with
  | none => rfl
  | some s => by_cases le : spent x fit ≤ x.steps <;> simp [le]

theorem start_fit {x : PublicInput} {p : Global.Start} (h : Global.start x = some p) :
    x.rom.size ≤ 0xff00 := by
  by_contra bad
  simp [Global.start,bad] at h

theorem start_fields {x : PublicInput} {p : Global.Start} (h : Global.start x = some p)
    (fit : x.rom.size ≤ 0xff00) :
    residual (observed x fit).1 = some p.host ∧
    p.ticks = x.steps-spent x fit ∧ p.writes = before x fit := by
  rw [start_eq x fit] at h
  split at h
  · contradiction
  · next s e =>
    split at h
    · cases h; exact ⟨e,rfl,rfl⟩
    · contradiction

variable {I : Type} {e : Source I} {n : I → Nat} {x : I → PublicInput}

/-- The public startup and the residual execution share the same unary clock.
Stripping the ticks consumed by startup tells us whether it finished on time. -/
theorem Header.starts (p : Header e n x)
    (steps : Stream.Produces e (fun i => unary (x i).steps)) :
    Flag e (fun i => (Global.start (x i)).isSome) := by
  apply p.fits.cases
  · let g := fun i : {i // decide ((x i).rom.size ≤ 0xff00) = true} => i.val
    have fit (i : {i // decide ((x i).rom.size ≤ 0xff00) = true}) :
        (x (g i)).rom.size ≤ 0xff00 := of_decide_eq_true i.property
    have sub := p.pull (Link.map _ g)
    let c := fun i => (observed (x (g i)) (fit i)).1
    have live : Flag (e.map g) (fun i => (residual (c i)).isSome) :=
      Register.cursor.compute (x := c) (annotations sub fit).2.2
        (fun v => [(residual v).isSome])
    have time := ((annotations sub fit).1.spend (steps.pull (Link.map e g))).1
    refine (Register.bit.combine Register.bit (x := fun i => (residual (c i)).isSome)
      (y := fun i => decide (spent (x (g i)) (fit i) ≤ (x (g i)).steps))
      live time (fun a b => [a && b])).congr ?_
    intro i
    exact congrArg (fun b => [b]) (start_ok _ (fit i)).symm
  · refine (Stream.Produces.const _ [false]).congr ?_
    intro i
    simp [Global.start,of_decide_eq_false i.property]

end Uxn.ZK.Proof.Sources

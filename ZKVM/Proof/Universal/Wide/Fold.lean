import ZKVM.Proof.Universal.WordFold
import ZKVM.Proof.Universal.Wide.Native

/-! Keep the group challenge and the running Horner product in native
lanes. Only the input residuals and final group result cross the field
representation boundary. The same evaluator handles dense and streamed
quotient tables. -/
namespace Uxn.ZK.Proof.Universal.Geometry
open Proximity.Binary Wide
open Uxn.ZK.Proof.Additive (second third)
open private fillRows fillRows_eq from ZKVM.Proof.Universal.WordFold
open private score from ZKVM.Proof.Universal.Coset

set_option maxRecDepth 4096
set_option exponentiation.threshold 512
set_option maxHeartbeats 800000

namespace Evaluation
open private select from ZKVM.Proof.Universal.WordFold

private abbrev Ground (i : Nat) := (Packed.binary (Packed.correct i)).K
private def packed (x : W512) : Ground 9 := x.bits

private def accumulate (w : W512) (xs : List (Ground 9)) : W512 :=
  xs.reverse.foldl (fun a (x : Ground 9) => (W512.ofBits x).xor (w.full a)) (W512.embed 0)

private theorem step (w : W512) (x : Ground 9) (xs : List (Ground 9)) :
    accumulate w (x :: xs) = (W512.ofBits x).xor (w.full (accumulate w xs)) := by
  rw [accumulate,List.reverse_cons,List.foldl_append]
  rfl

private theorem accumulate_eq (z : Ground 9) (xs : List (Ground 9)) :
    packed (accumulate (W512.ofBits z) xs) = fold z xs := by
  induction xs with
  | nil =>
    let zero := packed (W512.embed 0)
    have idempotent : zero + zero = zero := by
      change BitVec.xor (n := 512) (W512.embed 0).bits (W512.embed 0).bits = (W512.embed 0).bits
      rw [show (W512.embed 0).bits = 0 by rfl]
      rfl
    rw [accumulate,fold]
    exact add_left_cancel (idempotent.trans (add_zero _).symm)
  | cons x xs ih =>
    rw [step,fold,← ih]
    let r := accumulate (W512.ofBits z) xs
    refine (W512.xor_eq (W512.ofBits x) ((W512.ofBits z).full r)).trans ?_
    have step : ((W512.ofBits z).full r).bits = (Packed.ops 9).mul z r.bits :=
      (W512.full_eq _ _).trans (congrArg (fun t => (Packed.ops 9).mul t r.bits) (W512.bits_ofBits z))
    exact congrArg₂ (BitVec.xor (n := 512)) (W512.bits_ofBits x) step

private def wideMachine (z : Ground 9) : Evaluation z :=
  let w := W512.ofBits z
  ⟨fun xs => packed (accumulate w xs),accumulate_eq z⟩

private def wideSelect (i : Nat) (z : Ground i) : Evaluation z :=
  if h : i = 9 then (h.symm ▸ wideMachine : (x : Ground i) → Evaluation x) z
  else select i z

@[noinline] private def widePrepare {c h : Nat} (z : Scalar c h) : Evaluation z :=
  wideSelect ((Proximity.required c 0 (h+1+1)-1).log2+1) z

private theorem unique {K : Type} [Field K] (z : K) (x y : Evaluation z) : x = y := by
  have e : x.run = y.run := funext fun xs => (x.correct xs).trans (y.correct xs).symm
  cases x
  cases y
  simp only at e
  cases e
  rfl

@[csimp] theorem prepare_wide : @prepare = @widePrepare := by
  funext c h z
  exact unique z _ _

end Evaluation

variable {c h k s : Nat} {slots : Fin s → Row h}
variable (g : Air (grid c slots) (Fin k)) (z : Scalar c h)

@[noinline] private def wideEvaluate (plan : Evaluation z) (a : Fin s) (p : Scalar c h)
    (x y : Vector (Scalar c h) k) :=
  plan.run (g.run a p (fun j => x[j.val]) (fun j => y[j.val]))

private def wideGroup (w : Coset.Sample c h k) (a : Fin s) : Cells c h :=
  let plan := Evaluation.prepare z
  let mask := Adjacent.index (slots a)
  fillRows h fun i =>
    let j := Coset.shift mask i
    wideEvaluate g z plan a w.points[i.val] w.rows[i.val] w.rows[j.val] * w.den

@[csimp] theorem evalGroup_wide : @evalGroup = @wideGroup := by
  funext c h k s slots g z w a
  simp only [evalGroup,wideGroup,fillRows_eq,score,wideEvaluate,Evaluation.correct]
  rfl

end Uxn.ZK.Proof.Universal.Geometry

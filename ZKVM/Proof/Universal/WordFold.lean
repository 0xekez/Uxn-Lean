import ZKVM.Proof.Universal.Stripe

/-! All residuals in a group are folded with one challenge. Keep it
and the Horner accumulator in registers throughout each row. -/
namespace Uxn.ZK.Proof.Universal.Geometry
open Proximity.Binary Packed.Word

structure Evaluation {K : Type} [Field K] (z : K) where
  run : List K → K
  correct : ∀ xs, run xs = fold z xs

namespace Evaluation

private abbrev F (i : Nat) := (Packed.binary (Packed.correct i)).K

private def scalar (x : UInt64) : F 6 := x.toBitVec

private def horner (w : UInt64) : (@& List (F 6)) → UInt64
  | [] => 0
  | x :: xs => UInt64.ofBitVec x ^^^ m64 w (horner w xs)

private theorem horner_eq (z : F 6) (xs : List (F 6)) :
    scalar (horner (UInt64.ofBitVec z) xs) = fold z xs := by
  induction xs with
  | nil =>
    have idempotent : scalar 0 + scalar 0 = scalar 0 := rfl
    rw [horner,fold]
    exact add_left_cancel (idempotent.trans (add_zero _).symm)
  | cons x xs ih =>
    rw [horner,fold,← ih]
    unfold scalar
    rw [UInt64.toBitVec_xor,m64_eq]
    rfl

private def machine (z : F 6) : Evaluation z :=
  let w := UInt64.ofBitVec z
  ⟨fun xs => scalar (horner w xs),horner_eq z⟩

private def select (i : Nat) (z : F i) : Evaluation z :=
  if h : i = 6 then (h.symm ▸ machine : (x : F i) → Evaluation x) z
  else ⟨fold z, fun _ => rfl⟩

variable {c h : Nat}

@[noinline] def prepare (z : Scalar c h) : Evaluation z :=
  select ((Proximity.required c 0 (h+1+1)-1).log2+1) z

end Evaluation

variable {c h k s : Nat} {slots : Fin s → Row h}
variable (g : Air (grid c slots) (Fin k)) (z : Scalar c h)

@[noinline] private def evaluate (plan : Evaluation z) (a : Fin s) (p : Scalar c h)
    (x y : Vector (Scalar c h) k) :=
  plan.run (g.run a p (fun j => x[j.val]) (fun j => y[j.val]))

/-- Only the zero translation evaluates all local CPU constraints.
Partition it by row so all three workers share that work. -/
private def fillRows {K : Type} (d : Nat) (f : Fin (2^d) → K) :=
  let output := Stripe.generate f
  Coset.fill (d := d) output.get

private theorem fillRows_eq {K : Type} (d : Nat) (f : Fin (2^d) → K) :
    fillRows d f = Coset.fill (d := d) f := by
  simp only [fillRows,Stripe.generate_eq]
  apply congrArg
  funext i
  exact Vector.getElem_ofFn ..

private def preparedGroup (w : Coset.Sample c h k) (a : Fin s) : Cells c h :=
  let plan := Evaluation.prepare z
  let mask := Adjacent.index (slots a)
  fillRows h fun i =>
    let j := Coset.shift mask i
    evaluate g z plan a w.points[i.val] w.rows[i.val] w.rows[j.val] * w.den

open private score from ZKVM.Proof.Universal.Coset in
@[csimp] theorem evalGroup_prepared : @evalGroup = @preparedGroup := by
  funext c h k s slots g z w a
  simp only [evalGroup,preparedGroup,fillRows_eq,score,evaluate,Evaluation.correct]
  rfl

end Uxn.ZK.Proof.Universal.Geometry

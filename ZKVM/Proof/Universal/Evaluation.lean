import ZKVM.Proof.Universal.Geometry

/-! Horner evaluation for the scalar challenges used in the AIR. -/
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

end Uxn.ZK.Proof.Universal.Geometry

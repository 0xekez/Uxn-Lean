import ZKVM.Proof.Proximity.WordMul
import ZKVM.Proof.Universal.Streaming.PointPlan

/-! Evaluate one point in word registers when the selected tower has
width 64. Only the final scalar crosses back into the field representation. -/
namespace Uxn.ZK.Proof.Universal.Streaming.PointPlan
open Geometry Transform Proximity.Binary

private abbrev F (i : Nat) := (Packed.binary (Packed.correct i)).K
variable {d : Nat}

private def scalar (x : UInt64) : F 6 := x.toBitVec

@[inline] private def step (x a b : UInt64) := a ^^^ Packed.Word.product x b

private theorem step_eq (x : F 6) (a b : UInt64) :
    scalar (step (UInt64.ofBitVec x) a b) = scalar a + x * scalar b := by
  unfold step scalar
  rw [Packed.Word.product_eq,UInt64.toBitVec_xor,Packed.Word.m64_eq]
  rfl

private def evaluate (r : UInt64) :
    {d : Nat} → (@& Path (F 6) d) → (@& Tree (F 6) d) → (@& Tree (F 6) d) → UInt64
  | _, .endAt, .one a, .one b =>
    let u := UInt64.ofBitVec a
    step r u (UInt64.ofBitVec b ^^^ u)
  | _, .step x p, .pair a b, .pair u v =>
    step (UInt64.ofBitVec x) (evaluate r p a u) (evaluate r p b v)

private theorem evaluate_eq (r : F 6) (p : Path (F 6) d) (a b : Tree (F 6) d) :
    scalar (evaluate (UInt64.ofBitVec r) p a b) = read r p a b := by
  induction p with
  | endAt =>
    cases a
    cases b
    rw [evaluate,step_eq,read]
    rfl
  | step x p ih =>
    cases a
    cases b
    rw [evaluate,step_eq,ih,ih,read]

private def optimized (i : Nat) : F i → Path (F i) d → Tree (F i) d → Tree (F i) d → F i :=
  if h : i = 6 then
    h.symm ▸ (fun (r : F 6) (p : Path (F 6) d) a b =>
      scalar (evaluate (UInt64.ofBitVec r) p a b))
  else fun r p a b => read r p a b

private theorem optimized_eq (i : Nat) (r : F i) (p : Path (F i) d) (a b : Tree (F i) d) :
    optimized i r p a b = read r p a b := by
  unfold optimized
  split
  · subst i
    exact evaluate_eq ..
  · rfl

variable {c h : Nat}

def wordRead (r : Scalar c h) (p : Path (Scalar c h) d) (a b : Tree (Scalar c h) d) :
    Scalar c h :=
  optimized ((Proximity.required c 0 (h+1+1)-1).log2+1) r p a b

theorem wordRead_eq (r : Scalar c h) (p : Path (Scalar c h) d) (a b : Tree (Scalar c h) d) :
    wordRead r p a b = read r p a b := optimized_eq _ r p a b

end Uxn.ZK.Proof.Universal.Streaming.PointPlan

import ZKVM.Proof.Universal.Normalized

/-! A scalar observation after an additive transform is a linear form.
Transpose only the stages with a fixed output address. Its coefficients
can be shared across every choice of the low address bits. -/
namespace Uxn.ZK.Transparent.Adjoint
open Proof.Proximity (VectorBits)
open Proof.Universal.Transform
open Proof.Additive (Table)
open private both both_get combine separate from ZKVM.Proof.Universal.Normalized

variable {K : Type} [Field K] {d : Nat}

def dot : {d : Nat} → Tree K d → Tree K d → K
  | _, .one x, .one y => x*y
  | _, .pair a b, .pair u v => dot a u + dot b v

private def dual (x a b : K) : K × K :=
  let r := b-x*a
  (a-r,r)

private theorem local_dot (x a b u v : Tree K d) :
    dot (both dual x a b).1 u + dot (both dual x a b).2 v =
      dot a (both separate x u v).1 + dot b (both separate x u v).2 := by
  induction x with
  | one =>
    cases a; cases b; cases u; cases v
    simp only [dot,both,dual,separate]
    ring
  | pair l r il ir =>
    cases a; cases b; cases u; cases v
    simp only [dot,both]
    rw [add_add_add_comm,il,ir,add_add_add_comm]

/-- Transpose the interpolation on a coset, visiting the child stages
before the butterflies at this level. -/
def push : {d : Nat} → Plan K d → Tree K d → Tree K d
  | _, .point, w => w
  | _, .step x _ _ p, .pair a b =>
    let y := both dual x (push p a) (push p b)
    .pair y.1 y.2

theorem push_dot (p : Plan K d) (w a : Tree K d) :
    dot (push p w) a = dot w (normalizedForward p a) := by
  induction p with
  | point => rfl
  | step x _ _ p ih =>
    cases w; cases a
    simp only [push,dot,normalizedForward,local_dot,ih]

private def tail (i : VectorBits (d+1)) : VectorBits d :=
  Fin.tail (α := fun _ => Bool) i

/-- Pull one weighted observation back through the evaluation, stopping
immediately before the two input cosets are interpolated. -/
def pull : {d : Nat} → Plan K d → VectorBits d → K → Tree K d
  | _, .point, _, w => .one w
  | _, .step x _ _ p, i, w =>
    let t := x.get (tail i)
    .pair (pull p (tail i) w) (pull p (tail i) (w * (if i 0 then t+1 else t)))

private theorem split_dot (x a b : Tree K d) (i : VectorBits (d+1)) (w : K) :
    w * a.get (tail i) +
      (w * (if i 0 then x.get (tail i)+1 else x.get (tail i))) * b.get (tail i) =
      w * (Table.pair (both combine x a b).1 (both combine x a b).2).get i := by
  have e := both_get combine x a b (tail i)
  rw [Table.get]
  change _ = w * Table.get _ (tail i)
  cases i 0
  · simp only [Bool.false_eq_true,if_false,e.1,combine]
    ring
  · simp only [if_true,e.2,combine]
    ring

theorem pull_dot (r : K) (p : Plan K d) (i : VectorBits d) (a b : Tree K d) (w : K) :
    dot (pull p i (w*(1-r))) a + dot (pull p i (w*r)) b =
      w * (normalizedInverse r p a b).get i := by
  induction p generalizing w with
  | point =>
    cases a; cases b
    simp only [pull,dot,normalizedInverse,Table.get]
    ring
  | step x _ _ p ih =>
    cases a; cases b
    simp only [pull,dot,normalizedInverse]
    rw [add_add_add_comm,ih, mul_right_comm w (1-r),mul_right_comm w r,ih,split_dot]

theorem combined (r : K) (source target : Plan K d) (i : VectorBits d) (a b : Tree K d) :
    dot (pull target i (1-r)) a + dot (push source (pull target i r)) b =
      (normalizedInverse r target a (normalizedForward source b)).get i := by
  rw [push_dot]
  simpa only [one_mul] using pull_dot r target i a (normalizedForward source b) 1

end Uxn.ZK.Transparent.Adjoint

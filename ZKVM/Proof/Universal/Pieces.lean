import ZKVM.Proof.Universal.Compressed

/-! Evaluate the three cosets of a quotient group in parallel. While
two workers evaluate the nonzero cosets, the caller evaluates the zero
coset and transforms the first quotient piece. Reuse its two nonzero
tables to extract the second piece. The divisor is constant on each coset. -/
namespace Uxn.ZK.Proof.Universal.Engine
open Geometry Circuit Proximity
open Uxn.ZK.Proof.Additive (label unit ratio second third)
open Constraint (subspace)
variable {c h : Nat}

def pieces (left right : Transform.Mix (Scalar c h) (Constraint.dim 0 (h+1)))
    (q : DataAt c h) (mask : Cells c h) : Buffer c h × Buffer c h :=
  let u := subspace c 0 (h+1)
  let b := second c 0 (h+1)
  let t := third c 0 (h+1)
  let atZero := q 0
  let low := Uxn.ZK.Proof.Additive.extend u 0 b atZero mask
  let high := ratio u low q
  (Transform.normalizedFreeze left atZero mask,Transform.normalizedFreeze right (high b) (high t))

@[noinline,nospecialize] private def divide {K : Type} [Sub K] [Mul K] {d : Nat}
    (inv : K) (x y : Transform.Tree K d) : Transform.Tree K d :=
  Transform.zip (fun a b => (a-b)*inv) x y

private def extract (low : Buffer c h) (values : Cells c h) (i : Fin 4) : Cells c h :=
  let t := label c 0 (h+1) (unit i)
  let inv := ((subspace c 0 (h+1)).vanish (t-0))⁻¹
  divide inv (low.get (unit i)) values

def fastPieces (left right : Transform.Mix (Scalar c h) (Constraint.dim 0 (h+1)))
    (q : DataAt c h) (mask : Cells c h) : Buffer c h × Buffer c h :=
  let t := label c 0 (h+1)
  let a := Task.spawn fun _ => q (t (unit 0))
  let b := Task.spawn fun _ => q (t (unit 1))
  let low := Transform.normalizedFreeze left (q 0) mask
  (low,Transform.normalizedFreeze right (extract low a.get 0) (extract low b.get 1))

private theorem extract_eq (q : DataAt c h) (mask : Cells c h) (i : Fin 4) :
    let u := subspace c 0 (h+1)
    let b := second c 0 (h+1)
    let t := label c 0 (h+1)
    extract (Transform.normalizedFreeze (Transform.normalizedMix u 0 b t) (q 0) mask)
      (q (t (unit i))) i =
      ratio u (Uxn.ZK.Proof.Additive.extend u 0 b (q 0) mask) q (t (unit i)) := by
  apply Transform.ext
  intro j
  simp only [extract,Transform.normalized_freeze,Transform.freeze_eq,divide,ratio,
    Transform.zip_get,Uxn.ZK.Proof.Additive.Table.get_build,div_eq_mul_inv]

theorem fastPieces_eq (q : DataAt c h) (mask : Cells c h) :
    let u := subspace c 0 (h+1)
    let t := label c 0 (h+1)
    let b := second c 0 (h+1)
    let left := Transform.normalizedMix u 0 b t
    let right := Transform.normalizedMix u b (third c 0 (h+1)) t
    fastPieces left right q mask = pieces left right q mask := by
  simp only [fastPieces,pieces,Task.spawn,extract_eq]
  rfl

end Uxn.ZK.Proof.Universal.Engine

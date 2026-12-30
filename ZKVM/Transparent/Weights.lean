import ZKVM.Transparent.OctetProduct
import ZKVM.Proof.Universal.Processor
import ZKVM.Proof.Universal.Processor.Uxn

/-! On a private port, most values are zero or one. Accumulate a dot
product with shared challenge powers and skip the corresponding full
field multiplications. Nothing requires a Boolean input. -/
namespace Uxn.ZK.Transparent.Weights
open Proof.Universal
open Proof.Universal.Geometry
open Proof.Universal.Cpu.Air
open Proof.Universal.AdjacentAir
open Proof.Universal.AdjacentAir.Peripherals

section
variable {K : Type} [Field K] [DecidableEq K]

private def run : List K → List K → K → K
  | w :: ws, x :: xs, a =>
    run ws xs (if x = 0 then a else if x = 1 then a+w else a+w*x)
  | _, _, a => a

private theorem linear (z : K) {m : Nat} (v : Fin m → K) (a b : K) :
    run (List.ofFn fun i : Fin m => b*z^i.val) (List.ofFn v) a =
      a+b*fold z (List.ofFn v) := by
  induction m generalizing a b with
  | zero => simp [run,fold]
  | succ m ih =>
    have pow : (fun i : Fin m => b*z^i.succ.val) = fun i : Fin m => b*z*z^i.val := by
      funext j
      rw [Fin.val_succ,pow_succ',mul_assoc]
    simp only [List.ofFn_succ,run,Fin.val_zero,pow_zero,mul_one,pow,fold]
    rw [ih (fun i => v i.succ) _ (b*z)]
    split
    · next h => rw [h]; ring
    · split
      · next h => rw [h]; ring
      · ring

end

variable {c h k l u w : Nat} {x : PublicInput} {v : Core c h k x}

private def powers (z : Scalar c h) (l : Nat) :=
  List.ofFn fun i : Fin l => 1*z^i.val

private def summary (p : Port (Scalar c h) k l) (b : Matrix c h k)
    (ws : List (Scalar c h)) : Row h → Scalar c h :=
  fun i => run ws (List.ofFn (p.run (Relay.line b i))) 0

private theorem summary_eq (p : Port (Scalar c h) k l) (b : Matrix c h k)
    (z : Scalar c h) :
    summary p b (powers z l) = Relay.summary p z b := by
  funext i
  rw [summary,powers,linear,zero_add,one_mul,Relay.summary,Relay.digest_eq]
  rfl

end Uxn.ZK.Transparent.Weights

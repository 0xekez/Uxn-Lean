import ZKVM.Proof.Universal.Producer.Peripherals.Writes
import ZKVM.Proof.Universal.Producer.Peripherals.Memory
import ZKVM.Proof.Universal.Producer.Peripherals.Arguments

/-! Assemble the full peripheral assignment on the prover's linear
budget. The first-stage stream and all post-challenge streams use
only the processor columns plus the public header. -/
namespace Uxn.ZK.Proof.Universal.Producer.Peripherals
open Compute Uxn.ZK.Proof.Stream Geometry Arithmetic AdjacentAir
open Uxn.ZK.Proof.Sources (Header)

variable {I : Type} {e : Uxn.ZK.Proof.Stream.Source I} {u : Env I} {c h n k : I → Nat}
    {x : I → PublicInput} {y : I → PublicOutput}
    {v : Cores c h k x} {s : Sources c h k} {rs : I → List Sample}

theorem assignment (d : Grid e u c h) (head : Header e n x) (cols : Count u k)
    (inp : Input e u v s) (rom : ∀ i, (x i).rom.size ≤ 0xff00)
    (height : ∀ i, bootClockBits (x i) ≤ h i) (fits : ∀ i, Padding.Fits (x i) (rs i))
    (cells : ∀ i, (Arguments.table (x i)).length ≤ 2^h i)
    (ok : ∀ i, (v i).Honest (height i) (y i) (rs i) (s i)) :
    Assignment e u (fun i => AdjacentAir.Peripherals.witness (x i) (rs i) (s i)) := by
  have mem := memory d head cols inp rom height fits (fun i => (ok i).slots)
  have arg := arguments d head cols inp (fun i => (ok i).size) (fun i => (ok i).reports)
    (fun i => (ok i).sublist) cells
  refine ⟨inp.rows.append (mem.before.append arg.before),?_⟩
  intro J b w g a l p access alpha
  have write := writes (d.pull l p access) (cols.pull access) (inp.pull l access)
    (fun i => (ok (g i)).linked) alpha
  exact (mem.after g a l p access alpha).append ((arg.after g a l p access alpha).append write)

end Uxn.ZK.Proof.Universal.Producer.Peripherals

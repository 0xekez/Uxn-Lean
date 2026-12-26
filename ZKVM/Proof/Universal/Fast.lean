import ZKVM.Proof.Universal.Processor
import ZKVM.Proof.Universal.AdjacentAir.Peripherals.Fast

/-! Materialize the public ROM polynomials on the prover's quotient
cosets. The verifier evaluates them only at the sampled points. -/
namespace Uxn.ZK.Proof.Universal.Processor
open AdjacentAir Geometry
variable (p : Processor)

def fastGates (n : Nat) (x : PublicInput) (y : PublicOutput) (z : Scalar (p.cap n x y) (Limits.depth n x)) :=
  Relay.bundle (p.routing n (p.cap n x y) x y) z
    (Peripherals.fastLayout (p.build n (p.cap n x y) x y) y z)

theorem fastGates_eq (n : Nat) (x : PublicInput) (y : PublicOutput) :
    p.fastGates n x y = (p.circuit n x y).gates := by
  funext z
  rw [fastGates,Peripherals.fastLayout_eq]
  rfl

def accelerated (n : Nat) (x : PublicInput) (y : PublicOutput) :
    Circuit n (p.cap n x y) (Limits.depth n x) (p.width n x y) 14 (Limits.depth n x+1) :=
  { p.circuit n x y with
    gates := p.fastGates n x y
    localRight := by rw [fastGates_eq]; exact (p.circuit n x y).localRight
    size := by rw [fastGates_eq]; exact (p.circuit n x y).size }

theorem accelerated_eq (n : Nat) (x : PublicInput) (y : PublicOutput) :
    p.accelerated n x y = p.circuit n x y := by
  simp only [accelerated,fastGates_eq]

end Uxn.ZK.Proof.Universal.Processor

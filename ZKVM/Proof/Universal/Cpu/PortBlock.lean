import ZKVM.Proof.Universal.Cpu.Compact
import ZKVM.Proof.Universal.Cpu.FastRouter
import ZKVM.Proof.Universal.AdjacentAir.Core
import ZKVM.Proof.Universal.Cpu.Exact

namespace Uxn.ZK.Proof.Universal.Cpu.Body
open Cpu.Air AdjacentAir Polynomial
variable {K : Type} [Field K] {k : Nat}

/-- Both inputs may be arbitrary linear ports. The product comes from
the last row of the streamed multiplier. -/
def routed (d : Nat) (body : Port K k 1605) (product : Port K k 32) :
    Block K k d 2 where
  run _ p := (read (body.run p)).portResiduals (product.run p)
  count := 1925
  bounded _ _ := (port_count ..).le
  degree p hp := by
    obtain ⟨a,ha,ea⟩ := body.degree d p hp
    obtain ⟨z,hz,ez⟩ := product.degree d p hp
    obtain ⟨r,w⟩ := read_small ha
    refine ⟨(read a).portResiduals z,?_,?_⟩
    · rw [two_mul]
      exact port_degree r w hz
    · intro t
      rw [ea,ez,read_map _ (eval_zero),eval_port]

end Uxn.ZK.Proof.Universal.Cpu.Body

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

def portBlock (K : Type) [Field K] (d : Nat) : Block K 1637 d 2 :=
  routed d (Port.pick (Fin.castAdd 32)) (Port.pick (Fin.natAdd 1605))

theorem portBlock_run (d : Nat) (x : K) (p : Lane K 1605) (z : Lane K 32) :
    (portBlock K d).run x (Fin.append p z) = (read p).portResiduals z := by
  change (read (Fin.append p z ∘ Fin.castAdd 32)).portResiduals
    (Fin.append p z ∘ Fin.natAdd 1605) = _
  rw [show Fin.append p z ∘ Fin.castAdd 32 = p from funext (Fin.append_left p z),
    show Fin.append p z ∘ Fin.natAdd 1605 = z from funext (Fin.append_right p z)]

end Uxn.ZK.Proof.Universal.Cpu.Body

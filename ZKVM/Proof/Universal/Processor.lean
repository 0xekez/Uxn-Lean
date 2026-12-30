import ZKVM.Proof.Universal.Processor.Circuit
import ZKVM.Proof.Universal.Privacy.Distance
import ZKVM.Proof.Universal.TraceFast

/-! Attach the honest assignment and the oracle protocol's privacy
and implementation proofs to the compiled processor circuit. -/
namespace Uxn.ZK.Proof.Universal
open AdjacentAir Geometry

namespace Processor
variable (p : Processor)

def instanceAt (n : Nat) (x : PublicInput) (y : PublicOutput) : Instance n :=
  ⟨_,_,_,_,_,p.circuit n x y⟩

def assignment (n : Nat) (x : PublicInput) (y : PublicOutput) (t : Trace) :
    (p.instanceAt n x y).Witness :=
  Relay.extend (p.routing n (p.cap n x y) x y)
    (Peripherals.witness x t.rows (p.source n (p.cap n x y) x y t.rows))

theorem honestAt (n : Nat) (x : PublicInput) (y : PublicOutput) (t : Trace)
    (ok : execution.valid x y t) : (p.circuit n x y).Honest (p.assignment n x y t) := by
  obtain ⟨rom,links,chain,perm⟩ := ok
  have path := (Console.path_iff x).mpr links
  let c := p.cap n x y
  exact Relay.honest (p.routing n c x y) y (p.circuit n x y)
    (Peripherals.witness x t.rows (p.source n c x y t.rows)) (fun _ _ ok => ok)
    (Peripherals.complete (p.honest n c x y _ rom path) rom (Limits.cells n x)
      ⟨links.bounded,path.accesses⟩ (sort_correct.2.2 _ _ _ perm chain))

def family : Family execution where
  task := p.instanceAt
  assignment := p.assignment
  realize := p.honestAt
  bound := p.binding
  capacity := Limits.cap_poly p.widthPoly' p.gatesPoly
  height := Limits.small
  cols := p.widthPoly'
  slots := Limits.small.add (.const 1)

def argument := p.family.argument p.family.simulation

theorem algebra : Algebra execution p.argument := p.family.algebra _

end Processor
end Uxn.ZK.Proof.Universal

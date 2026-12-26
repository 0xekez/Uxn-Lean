import ZKVM.Proof.Universal.AdjacentAir.Slots.ProductAir

/-! The shared CPU columns already hold both operands and the result.
Each of the sixteen multiplication stages needs only its own 113 advice bits. -/
namespace Uxn.ZK.Proof.Universal.AdjacentAir.Slots.Product.Stream
open Cpu.Air Cpu.Layout
variable {R : Type}

structure Advice (R : Type) where
  stage : Cpu.Air.Mul.Stage R 16
  acc : Lane R 32
  bit : R
  shifted : Lane R 32

def advice : Cpu.Layout R 113 (Advice R) :=
  (pair Cpu.Alu.stage (pair (word 32) (pair scalar (word 32)))).trans
    ⟨fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩,
      fun v => (v.stage,v.acc,v.bit,v.shifted),fun _ => rfl,fun _ => rfl⟩

def project (r : Product.Row R) : Advice R :=
  ⟨r.stage,r.acc,r.bit,r.shifted⟩

end Uxn.ZK.Proof.Universal.AdjacentAir.Slots.Product.Stream
